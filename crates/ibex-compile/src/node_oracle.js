// Test-only .ibc interpreter. Native values and globals are supplied by Node,
// independently of the VM, so compiler extensions can be tested before runtime lanes land.
function executeIbc(blob, widths) {
  const u16 = p => blob.readUInt16LE(p), u32 = p => blob.readUInt32LE(p);
  function uleb(st) {
    let res = 0, shift = 0;
    for (;;) {
      const b = blob[st.p++];
      res |= (b & 0x7f) << shift;
      if ((b & 0x80) === 0) return res >>> 0;
      shift += 7;
    }
  }
  const globals = Object.create(globalThis);
  const numStrings = u32(20);
  const strings = [];
  if (numStrings > 0) {
    const sBase = u32(16), ovCount = u32(sBase);
    const dirOff = sBase + 8, ovOff = dirOff + numStrings * 4, dataOff = ovOff + ovCount * 8;
    for (let i = 0; i < numStrings; i++) {
      const w = u32(dirOff + i * 4), isTwoByte = (w & 1) !== 0, lf = w >>> 24;
      let rel, len;
      if (lf === 255) {
        const oi = (w >>> 1) & 0x7fffff;
        rel = u32(ovOff + oi * 8); len = u32(ovOff + oi * 8 + 4);
      } else {
        rel = (w >>> 1) & 0x7fffff; len = lf;
      }
      strings.push(blob.subarray(dataOff + rel, dataOff + rel + len).toString(isTwoByte ? 'utf16le' : 'utf8'));
    }
  }
  function decodeLitSlice(st, count) {
    const out = [];
    while (out.length < count) {
      const tag = blob[st.p++];
      switch (tag) {
        case 0: out.push(undefined); break;
        case 1: out.push(null); break;
        case 2: out.push(false); break;
        case 3: out.push(true); break;
        case 4: out.push(0); break;
        case 5: out.push(1); break;
        case 6: out.push(blob.readInt8(st.p)); st.p += 1; break;
        case 7: out.push(blob.readInt16LE(st.p)); st.p += 2; break;
        case 8: out.push(blob.readInt32LE(st.p)); st.p += 4; break;
        case 9: out.push(blob.readDoubleLE(st.p)); st.p += 8; break;
        case 10: out.push(strings[blob[st.p++]]); break;
        case 11: out.push(strings[u16(st.p)]); st.p += 2; break;
        case 12: out.push(strings[u32(st.p)]); st.p += 4; break;
        case 13: { const run = blob[st.p++]; for (let k = 0; k < run; k++) out.push(undefined); break; }
        default: throw Error('bad literal tag ' + tag);
      }
    }
    return out;
  }
  function makeObjTmpl(id) {
    const base = u32(32), numObj = u32(36);
    const rawNk = u32(base), wide = (rawNk & 0x80000000) !== 0, numKs = rawNk & 0x7fffffff;
    const ksLen = u32(base + 4), stride = wide ? 4 : 2;
    const ksDirOff = base + 12, valDirOff = ksDirOff + numKs * stride;
    const ksBlobOff = valDirOff + numObj * stride, valBlobOff = ksBlobOff + ksLen;
    const valRel = wide ? u32(valDirOff + id * 4) : u16(valDirOff + id * 2);
    const vst = { p: valBlobOff + valRel };
    const ksId = uleb(vst);
    const ksRel = wide ? u32(ksDirOff + ksId * 4) : u16(ksDirOff + ksId * 2);
    const kst = { p: ksBlobOff + ksRel };
    const cnt = uleb(kst);
    const keys = [];
    for (let i = 0; i < cnt; i++) keys.push(strings[uleb(kst)]);
    const vals = decodeLitSlice(vst, cnt);
    const obj = {};
    for (let i = 0; i < cnt; i++) {
      Object.defineProperty(obj, keys[i], { value: vals[i], writable: true, enumerable: true, configurable: true });
    }
    return obj;
  }
  function makeArrTmpl(id) {
    const base = u32(40), numArr = u32(44);
    const ahdr = u32(base), wide = (ahdr & 0x80000000) !== 0, stride = wide ? 4 : 2;
    const dirOff = base + 4, blobOff = dirOff + numArr * stride;
    const rel = wide ? u32(dirOff + id * 4) : u16(dirOff + id * 2);
    const st = { p: blobOff + rel };
    const cnt = uleb(st);
    return decodeLitSlice(st, cnt);
  }
  const excMap = new Map();
  if (u32(64) > 0) {
    const eBase = u32(60), numExcFuncs = u32(eBase);
    const dirOff = eBase + 8, streamOff = dirOff + numExcFuncs * 8;
    for (let i = 0; i < numExcFuncs; i++) {
      const fid = u32(dirOff + i * 8), rel = u32(dirOff + i * 8 + 4);
      const st = { p: streamOff + rel }, cnt = uleb(st), hs = [];
      for (let j = 0; j < cnt; j++) {
        const start = uleb(st), len = uleb(st), target = uleb(st), reg = uleb(st);
        hs.push({ start, end: start + len, target, reg });
      }
      excMap.set(fid, hs);
    }
  }
  const numFuncs = u32(8), funcsOff = u32(48), codeBase = u32(52);
  const ovOff = funcsOff + numFuncs * 12 + 4;
  const functions = Array.from({length: numFuncs}, (_, i) => {
    const p = funcsOff + i * 12, w0 = u32(p), w1 = u32(p + 4), w2 = u32(p + 8);
    let codeOff, codeLen, regs, flags;
    if ((w0 & 0x80000000) !== 0) {
      const op = ovOff + (w0 & 0x7fffffff) * 28;
      codeOff = u32(op); codeLen = u32(op + 4); regs = u16(op + 12); flags = u16(op + 20);
    } else {
      codeOff = w0 & 0x3fffff; regs = ((w0 >>> 22) & 0xff) + 1; codeLen = w1 & 0x3fff;
      flags = ((w2 >>> 20) & 0x7f) | (((w2 >>> 27) & 0x1f) << 8);
    }
    return { start: codeBase + codeOff, end: codeLen, regs, flags, handlers: excMap.get(i) || [] };
  });
  function checkDerived(fn, out) {
    if (fn && fn.__derived) {
      if (out === undefined) throw new ReferenceError('super() has not initialized this');
      if (out === null || (typeof out !== 'object' && typeof out !== 'function')) throw new TypeError('Derived constructor returned primitive');
    }
    return out;
  }
  function closure(id, upvalues=[]) {
    const flags = functions[id].flags;
    const f=function(...args) {const out=frame(id,args,this,upvalues);return new.target?checkDerived(f,out):out;};
    f.upvalues=upvalues;
    f.__derived=!!(flags&128);
    return f;
  }
  function typeofMatches(v, tag) {
    const t = tag & 0x7f;
    let hit;
    if (t === 8) hit = v !== null && (typeof v === 'object' || typeof v === 'function');
    else {
      const names = ['undefined','object','boolean','number','string','symbol','bigint','function'];
      hit = typeof v === names[t];
    }
    return !!(hit ^ ((tag & 0x80) !== 0));
  }
  function throwErr(kind, msg) {
    const ctors = [Error, TypeError, RangeError, ReferenceError, SyntaxError];
    throw new (ctors[kind] || Error)(msg);
  }
  function frame(id,args,receiver,upvalues) {
    const f=functions[id],r=Array(f.regs).fill(undefined);
    for(let i=0;i<args.length && i<r.length;i++)r[i]=args[i];
    let pc=0,fuel=1000000;
    while(pc<f.end) {
      if(--fuel===0)throw Error('oracle fuel exhausted');
      const p=f.start+pc,op=blob[p],a=blob[p+1],b=blob[p+2],c=blob[p+3];
      let next=pc+widths[op];
      try {
        switch(op) {
          case 0x00:return r[a]; case 0x01:return;
          case 0x02:r[a]=r[b];break; case 0x03:r[a]=undefined;break;
          case 0x04:r[a]=null;break; case 0x05:r[a]=true;break;case 0x06:r[a]=false;break;
          case 0x07:r[a]=0;break;case 0x08:r[a]=blob.readInt8(p+2);break;
          case 0x09:r[a]=blob.readInt32LE(p+2);break;
          case 0x0a:r[a]=blob.readDoubleLE(u32(24)+u16(p+2)*8);break;
          case 0x0b:r[a]=strings[u32(p+2)];break;
          case 0x0c:r[a]=globals;break;case 0x0d:r[a]=receiver;break;
          case 0x10:case 0x11:r[a]=r[b]+r[c];break;
          case 0x12:case 0x13:r[a]=r[b]-r[c];break;
          case 0x14:case 0x15:r[a]=r[b]*r[c];break;
          case 0x16:case 0x17:r[a]=r[b]/r[c];break;
          case 0x18:r[a]=r[b]%r[c];break;case 0x19:r[a]=-r[b];break;
          case 0x1a:r[a]=r[b]&r[c];break;case 0x1b:r[a]=r[b]|r[c];break;
          case 0x1c:r[a]=r[b]^r[c];break;case 0x1d:r[a]=~r[b];break;
          case 0x1e:r[a]=r[b]<<r[c];break;case 0x1f:r[a]=r[b]>>r[c];break;
          case 0x20:r[a]=r[b]>>>r[c];break;case 0x21:r[a]=!r[b];break;
          case 0x22:r[a]=typeof r[b];break;
          case 0x23:r[a]=r[b]+blob.readInt8(p+3);break;
          case 0x24:r[a]=r[b]&blob.readInt8(p+3);break;
          case 0x25:r[a]=r[b]<<c;break;case 0x26:r[a]=r[b]>>c;break;case 0x27:r[a]=r[b]>>>c;break;
          case 0x28:r[a]=r[b]==r[c];break;case 0x29:r[a]=r[b]!=r[c];break;
          case 0x2a:r[a]=r[b]===r[c];break;case 0x2b:r[a]=r[b]!==r[c];break;
          case 0x2c:r[a]=r[b]<r[c];break;case 0x2d:r[a]=r[b]<=r[c];break;
          case 0x2e:r[a]=r[b]>r[c];break;case 0x2f:r[a]=r[b]>=r[c];break;
          case 0x30:next=pc+blob.readInt16LE(p+1);break;
          case 0x31:next=pc+blob.readInt32LE(p+1);break;
          case 0x32:if(r[a])next=pc+blob.readInt16LE(p+2);break;
          case 0x33:if(!r[a])next=pc+blob.readInt16LE(p+2);break;
          case 0x34:case 0x35:if(r[a]<r[b])next=pc+blob.readInt16LE(p+3);break;
          case 0x36:if(r[a]<=r[b])next=pc+blob.readInt16LE(p+3);break;
          case 0x37:if(r[a]===r[b])next=pc+blob.readInt16LE(p+3);break;
          case 0x38:if(r[a]!==r[b])next=pc+blob.readInt16LE(p+3);break;
          case 0x39:if(++r[a]<r[b])next=pc+blob.readInt16LE(p+3);break;
          case 0x3a:if(r[a]===blob.readInt8(p+2))next=pc+blob.readInt16LE(p+3);break;
          case 0x3b:if(r[a]!==blob.readInt8(p+2))next=pc+blob.readInt16LE(p+3);break;
          case 0x40:r[a]={};break;
          case 0x41:r[a]=makeObjTmpl(u16(p+2));break;
          case 0x42:r[a]=r[b][strings[u16(p+3)]];break;
          case 0x43:r[a][strings[u16(p+3)]]=r[b];break;
          case 0x44:r[a]=globals[strings[u16(p+2)]];break;
          case 0x45:globals[strings[u16(p+2)]]=r[a];break;
          case 0x46:r[a]=r[b][r[c]];break;case 0x47:r[a][r[b]]=r[c];break;
          case 0x48:r[a]=[];break;
          case 0x49:r[a]=makeArrTmpl(u16(p+2));break;
          case 0x4a:r[a].push(r[b]);break;case 0x4b:r[a]=r[b].length;break;
          case 0x4c:r[a][Reflect.ownKeys(r[a])[b]]=r[c];break;
          case 0x4d:r[a]=Object.create(r[b]);break;
          case 0x4e:r[a]=delete r[b][strings[u16(p+3)]];break;
          case 0x4f:r[a]=delete r[b][r[c]];break;
          case 0x50:r[a]=closure(u16(p+2),Array(blob[p+4]).fill(undefined));break;
          case 0x51:r[a].upvalues[b]=r[c];break;case 0x52:r[a]=upvalues[b];break;
          case 0x53:r[a]={value:r[b]};break;case 0x54:r[a]=r[b].value;break;
          case 0x55:r[a].value=r[b];break;
          case 0x56:r[a]=Reflect.apply(r[b],r[b+1],r.slice(b+2,b+2+c));break;
          case 0x57:r[a]=Reflect.construct(r[b],r.slice(b+2,b+2+c));break;
          case 0x58:{
            const bid=u16(p+2),base=blob[p+4],argc=blob[p+5],ba=r.slice(base,base+argc);
            switch(bid){
              case 14:r[a]=Object.assign(...ba);break;
              case 15:r[a]=Object.create(ba[0]??null);break;
              case 98:r[a]=Math.pow(ba[0],ba[1]);break;
              case 170:r[a]=new RegExp(ba[0],ba[1]);break;
              case 180:r[a]=BigInt(ba[0]);break;
              case 256:r[a]=Reflect.ownKeys(ba[0]);break;
              case 261:r[a]=Object.setPrototypeOf(ba[0],ba[1]);break;
              case 262:if(ba[1]==='prototype'&&typeof ba[0]==='function'&&ba[2]&&'value'in ba[2]){ba[0].prototype=ba[2].value;r[a]=ba[0];}else{r[a]=Object.defineProperty(ba[0],ba[1],ba[2]);}break;
              case 16:r[a]=Object.freeze(ba[0]);break;
              case 400:r[a]=new WeakMap();break;
              case 401:{const [bm,t]=ba;if(!t||(typeof t!=='object'&&typeof t!=='function'))throw new TypeError('Cannot initialize private fields on a non-object');if(bm.has(t))throw new TypeError('Cannot initialize private fields twice on the same object');const rec=Object.create(null);bm.set(t,rec);r[a]=rec;break;}
              case 402:{const [bm,t]=ba;if(!t||(typeof t!=='object'&&typeof t!=='function')||!bm.has(t))throw new TypeError('Cannot read private member from an object whose class did not declare it');r[a]=bm.get(t);break;}
              case 403:{const [bm,t]=ba;if(!t||(typeof t!=='object'&&typeof t!=='function'))throw new TypeError("Right-hand side of 'in' is not an object");r[a]=bm.has(t);break;}
              case 404:throw new TypeError(String(ba[0]??'TypeError'));
              case 406:r[a]=new Uint8Array(Buffer.from(String(ba[0]??''),'hex'));break;
              case 407:{const [s,...ex]=ba,dst={};if(s!=null){const o=Object(s);for(const k of Reflect.ownKeys(o)){if(ex.includes(k))continue;const d=Object.getOwnPropertyDescriptor(o,k);if(d&&d.enumerable)Object.defineProperty(dst,k,{value:o[k],writable:true,enumerable:true,configurable:true});}}r[a]=dst;break;}
              case 408:r[a]=false;break;
              case 410:r[a]=new RegExp(ba[0],ba[1]).test(ba[2]);break;
              case 411:{for(const v of ba[1])ba[0].push(v);r[a]=undefined;break;}
              case 412:if(ba.length===2&&ba[1]===null){if(ba[0]===null){r[a]=null;}else{if(typeof ba[0]!=='function')throw new TypeError('Class extends value is not a constructor or null');const pr=ba[0].prototype;if(pr!==null&&typeof pr!=='object'&&typeof pr!=='function')throw new TypeError('Class extends value does not have valid prototype property');r[a]=pr;}}else if(ba.length===2&&ba[1]===undefined){r[a]=Object.getPrototypeOf(ba[0]);}else{r[a]=checkDerived(ba[0],Reflect.apply(ba[0],ba[1],ba.slice(2)));}break;
              case 413:r[a]=checkDerived(ba[0],Reflect.apply(ba[0],ba[1],ba[2]));break;
              case 414:r[a]=args.length;break;
              case 415:r[a]=checkDerived(ba[0],Reflect.apply(ba[0],ba[1],args));break;
              case 502:case 503:r[a]=ba[0];break;
              case 549:r[a]=(ba[0]&&typeof ba[0]==='object')?(typeof ba[0][Symbol.toPrimitive]==='function'?ba[0][Symbol.toPrimitive]('string'):String(ba[0])):ba[0];break;
              case 563:if(typeof ba[0]==='function'){const k=typeof ba[1]==='symbol'?(ba[1].description!==undefined?'['+ba[1].description+']':''):String(ba[1]);const nm=ba[2]?ba[2]+' '+k:k;Object.defineProperty(ba[0],'name',{value:nm,writable:false,enumerable:false,configurable:true});}r[a]=ba[0];break;
              case 550:r[a]=typeof ba[0]==='bigint'?ba[0]+BigInt(ba[1]):Number(ba[0])+ba[1];break;
              case 565:if(!globalThis.__tplCache)globalThis.__tplCache=Object.create(null);if(ba.length>=2){globalThis.__tplCache[ba[0]]=ba[1];r[a]=ba[1];}else{r[a]=globalThis.__tplCache[ba[0]];}break;
              case 568:{const out=[];if(ba[0]!=null){for(const k in ba[0])out.push(k);}r[a]=out;break;}
              case 570:{const seen=new Set();const walk=(v)=>{if((typeof v!=='object'&&typeof v!=='function')||v===null||seen.has(v)||Object.isFrozen(v))return;seen.add(v);const p=Object.getPrototypeOf(v);if(p)walk(p);for(const k of Reflect.ownKeys(v)){const d=Object.getOwnPropertyDescriptor(v,k);if(!d)continue;if('value'in d)walk(d.value);else{if(d.get)walk(d.get);if(d.set)walk(d.set);}}if(!ArrayBuffer.isView(v)||v.byteLength===0)Object.freeze(v);};walk(ba[0]);r[a]=ba[0];break;}
              case 571:Object.defineProperty(ba[0],ba[1],{value:ba[2],writable:true,enumerable:true,configurable:true});r[a]=ba[0];break;
              case 572:if(ba.length===2){const d=Boolean(ba[1]);r[a]=Promise.resolve(ba[0]).then(v=>({value:v,done:d}));}else{Promise.resolve(ba[0]).then(ba[1],ba[2]);r[a]=undefined;}break;
              case 574:{const [dst,s]=ba;if(s!=null){const o=Object(s);for(const k of Reflect.ownKeys(o)){const d=Object.getOwnPropertyDescriptor(o,k);if(d&&d.enumerable)Object.defineProperty(dst,k,{value:o[k],writable:true,enumerable:true,configurable:true});}}r[a]=dst;break;}
              case 575:{const out=[];for(;;){const res=Reflect.apply(ba[1],ba[0],[]);if(!res||(typeof res!=='object'&&typeof res!=='function'))throw new TypeError('Iterator result is not an object');if(res.done)break;out.push(res.value);}r[a]=out;break;}
              default:throw Error('unsupported builtin '+bid);
            }
            break;
          }
          case 0x59:r[a]=closure(u16(p+2),[r[blob[p+4]]]);break;
          case 0x5a:r[a]=Reflect.apply(r[b],undefined,[]);break;
          case 0x5b:r[a]=Reflect.apply(r[b],undefined,[r[c]]);break;
          case 0x5c:r[a]=Reflect.apply(r[b],undefined,[r[c],r[blob[p+4]]]);break;
          case 0x5d:r[a]=Reflect.apply(r[b],undefined,[r[c],r[blob[p+4]],r[blob[p+5]]]);break;
          case 0x5e:{const o=r[b];r[a]=Reflect.apply(o[strings[u16(p+3)]],o,[]);break;}
          case 0x5f:r[a]=args.slice(b);break;
          case 0x60:throw r[a];case 0x61:r[a]=r[b] instanceof r[c];break;
          case 0x62:r[a]=r[b] in r[c];break;
          case 0x63:r[a]=r[b]&u16(p+3);break;
          case 0x64:{const o=r[b];r[a]=Reflect.apply(o[strings[u16(p+4)]],o,[r[c]]);break;}
          case 0x65:{const o=r[b];r[a]=Reflect.apply(o[strings[u16(p+5)]],o,[r[c],r[blob[p+4]]]);break;}
          case 0x70:r[a]=1;break;
          case 0x71:r[a]=blob.readInt16LE(p+2);break;
          case 0x72:r[a]=strings[b];break;
          case 0x73:r[a]=strings[u16(p+2)];break;
          case 0x74:next=pc+blob.readInt8(p+1);break;
          case 0x75:if(r[a])next=pc+blob.readInt8(p+2);break;
          case 0x76:if(!r[a])next=pc+blob.readInt8(p+2);break;
          case 0x77:case 0x78:if(r[a]<r[b])next=pc+blob.readInt8(p+3);break;
          case 0x79:if(r[a]<=r[b])next=pc+blob.readInt8(p+3);break;
          case 0x7a:if(r[a]===r[b])next=pc+blob.readInt8(p+3);break;
          case 0x7b:if(r[a]!==r[b])next=pc+blob.readInt8(p+3);break;
          case 0x7c:if(++r[a]<r[b])next=pc+blob.readInt8(p+3);break;
          case 0x7d:if(r[a]===blob.readInt8(p+2))next=pc+blob.readInt8(p+3);break;
          case 0x7e:if(r[a]!==blob.readInt8(p+2))next=pc+blob.readInt8(p+3);break;
          case 0x7f:r[a]=r[b][strings[c]];break;
          case 0x80:r[a][strings[c]]=r[b];break;
          case 0x81:r[a]=globals[strings[b]];break;
          case 0x82:globals[strings[b]]=r[a];break;
          case 0x83:{const o=r[b];r[a]=Reflect.apply(o[strings[c]],o,[]);break;}
          case 0x84:{const o=r[b];r[a]=Reflect.apply(o[strings[blob[p+4]]],o,[r[c]]);break;}
          case 0x85:{const o=r[b];r[a]=Reflect.apply(o[strings[blob[p+5]]],o,[r[c],r[blob[p+4]]]);break;}
          case 0x86:r[a]=makeObjTmpl(b);break;
          case 0x87:r[a]=makeArrTmpl(b);break;
          case 0x88:r[a]=[];break;
          case 0x89:r[a]=closure(u16(p+2),[]);break;
          case 0x8a:r[a]=closure(b,[]);break;
          case 0x8b:r[a]=closure(b,Array(c).fill(undefined));break;
          case 0x8c:r[a]=closure(b,[r[c]]);break;
          case 0x8d:{for(let i=0;i<c;i++)r[a+i]=upvalues[b+i];break;}
          case 0x8e:if(typeofMatches(r[a],b))next=pc+blob.readInt16LE(p+3);break;
          case 0x8f:if(typeofMatches(r[a],b))next=pc+blob.readInt8(p+3);break;
          case 0x90:throwErr(a,strings[u16(p+2)]);break;
          case 0x91:throwErr(a,strings[b]);break;
          case 0x92:{const it=r[b];if(it==null)throw new TypeError('Value is not iterable');const res=Reflect.apply(it[Symbol.iterator],it,[]);if(!res||(typeof res!=='object'&&typeof res!=='function'))throw new TypeError('Result of the Symbol.iterator method is not an object');r[a]=res;break;}
          case 0x93:{const res=Reflect.apply(r[c],r[b],[]);if(!res||(typeof res!=='object'&&typeof res!=='function'))throw new TypeError('Iterator result is not an object');if(res.done)next=pc+blob.readInt16LE(p+4);else r[a]=res.value;break;}
          case 0x94:{const res=Reflect.apply(r[c],r[b],[]);if(!res||(typeof res!=='object'&&typeof res!=='function'))throw new TypeError('Iterator result is not an object');if(res.done)next=pc+blob.readInt8(p+4);else r[a]=res.value;break;}
          case 0x95:{const sup=b!==0;try{const rf=r[a].return;if(rf!=null){if(typeof rf!=='function')throw new TypeError('Iterator return is not callable');const cl=Reflect.apply(rf,r[a],[]);if(!cl||(typeof cl!=='object'&&typeof cl!=='function'))throw new TypeError('Iterator return result is not an object');}}catch(e){if(!sup)throw e;}break;}
          case 0x96:if(r[a]==null)throw new TypeError('Cannot destructure property of undefined or null');break;
          case 0x97:r[a]=r[b][c];break;
          case 0x98:r[a]=r[b][u16(p+3)];break;
          case 0x99:r[a][c]=r[b];break;
          case 0x9a:r[a][u16(p+3)]=r[b];break;
          case 0x9b:if(r[a]==null)next=pc+blob.readInt16LE(p+2);break;
          case 0x9c:if(r[a]==null)next=pc+blob.readInt8(p+2);break;
          case 0x9d:if(r[a]!=null)next=pc+blob.readInt16LE(p+2);break;
          case 0x9e:if(r[a]!=null)next=pc+blob.readInt8(p+2);break;
          case 0x9f:r[a]=Reflect.apply(r[b],r[c],[]);break;
          case 0xa0:r[a]=Reflect.apply(r[b],r[c],[r[blob[p+4]]]);break;
          case 0xa1:r[a]=Reflect.apply(r[b],r[c],[r[blob[p+4]],r[blob[p+5]]]);break;
          case 0xa2:{
            const fl=blob[p+4],kind=fl&3,en=!!(fl&4),hw=!!(fl&8),wr=!!(fl&16),cf=!(fl&32);
            const t=r[a],k=r[b],v=r[c];
            if(kind===0&&k==='prototype'&&typeof t==='function'&&!en&&!cf){t.prototype=v;}
            else{
              const d={enumerable:en,configurable:cf};
              if(kind===1)d.get=v;else if(kind===2)d.set=v;else{d.value=v;if(hw)d.writable=wr;}
              Object.defineProperty(t,k,d);
            }
            break;
          }
          default:throw Error('unsupported opcode '+op);
        }
        pc=next;
      } catch(error) {
        const handler=f.handlers.find(h=>pc>=h.start && pc<h.end);
        if(!handler)throw error;
        r[handler.reg]=error;pc=handler.target;
      }
    }
    throw Error('fell off bytecode');
  }
  const entryResult=frame(u32(12),[],undefined,[]);
  if(entryResult && typeof entryResult.then==='function')return entryResult.then(()=>globals.benchMain());
  return globals.benchMain();
}
