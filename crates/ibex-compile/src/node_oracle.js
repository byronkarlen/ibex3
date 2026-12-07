// Test-only .ibc interpreter. Native values and globals are supplied by Node,
// independently of the VM, so compiler extensions can be tested before runtime lanes land.
function executeIbc(blob, widths) {
  const u16 = p => blob.readUInt16LE(p), u32 = p => blob.readUInt32LE(p);
  const globals = Object.create(globalThis);
  const strings = Array.from({length:u32(20)}, (_,i) => {
    const p=u32(16)+i*16, start=u32(p);
    return blob.subarray(start,start+u32(p+4)).toString(blob[p+8]?'utf16le':'utf8');
  });
  function literal(p) {
    switch(blob[p]) {
      case 0:return undefined; case 1:return null; case 2:return !!blob[p+1];
      case 3:return blob.readDoubleLE(p+1); case 4:return strings[u32(p+1)];
      default:throw Error('bad literal');
    }
  }
  const functions = Array.from({length:u32(8)}, (_,i) => {
    const p=u32(48)+i*32;
    return {start:u32(52)+u32(p),end:u32(p+4),regs:u16(p+18),flags:u16(p+26),handlers:Array.from({length:u16(p+16)},(_,j)=>{
      const e=u32(60)+(u32(p+12)+j)*16;
      return {start:u32(e),end:u32(e+4),target:u32(e+8),reg:u16(e+12)};
    })};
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
          case 0x41:{
            const t=u32(u32(32)+u16(p+2)*4);r[a]={};
            for(let i=0;i<u16(t);i++){const k=t+2+i*13;Object.defineProperty(r[a],strings[u32(k)],{value:literal(k+4),writable:true,enumerable:true,configurable:true});}
            break;
          }
          case 0x42:r[a]=r[b][strings[u16(p+3)]];break;
          case 0x43:r[a][strings[u16(p+3)]]=r[b];break;
          case 0x44:r[a]=globals[strings[u16(p+2)]];break;
          case 0x45:globals[strings[u16(p+2)]]=r[a];break;
          case 0x46:r[a]=r[b][r[c]];break;case 0x47:r[a][r[b]]=r[c];break;
          case 0x48:r[a]=[];break;
          case 0x49:{const t=u32(u32(40)+u16(p+2)*4);r[a]=Array.from({length:u32(t)},(_,i)=>literal(t+4+i*9));break;}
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
