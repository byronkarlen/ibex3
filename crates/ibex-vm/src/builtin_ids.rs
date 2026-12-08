//! Compact `BuiltinId` table shared between `intrinsics.rs`, `builtins.rs`, and `builtins_extra.rs`.

#[repr(u32)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum BuiltinId {
    Noop = 0,
    // Global functions
    Print = 1,
    NowMs = 2,
    ParseInt = 3,
    ParseFloat = 4,
    GlobalIsNaN = 5,
    GlobalIsFinite = 6,
    InvokeHostCap = 7,
    // Object
    ObjectCtor = 10,
    ObjectKeys = 11,
    ObjectValues = 12,
    ObjectEntries = 13,
    ObjectAssign = 14,
    ObjectCreate = 15,
    ObjectFreeze = 16,
    ObjectIsFrozen = 17,
    ObjectGetProto = 18,
    ObjectHasOwn = 19,
    ObjectProtoHasOwn = 20,
    ObjectProtoToString = 21,
    // Array
    ArrayCtor = 30,
    ArrayIsArray = 31,
    ArrayFrom = 32,
    ArrayPush = 33,
    ArrayPop = 34,
    ArraySlice = 35,
    ArrayJoin = 36,
    ArrayIndexOf = 37,
    ArrayIncludes = 38,
    ArrayMap = 39,
    ArrayFilter = 40,
    ArrayReduce = 41,
    ArrayForEach = 42,
    ArraySome = 43,
    ArrayEvery = 44,
    ArrayFind = 45,
    ArrayConcat = 46,
    ArrayReverse = 47,
    ArrayFill = 48,
    ArrayShift = 49,
    ArraySort = 50,
    // String
    StringCtor = 60,
    StringFromCharCode = 61,
    StringSlice = 62,
    StringSubstring = 63,
    StringIndexOf = 64,
    StringIncludes = 65,
    StringStartsWith = 66,
    StringEndsWith = 67,
    StringSplit = 68,
    StringTrim = 69,
    StringToLower = 70,
    StringToUpper = 71,
    StringCharAt = 72,
    StringCharCodeAt = 73,
    StringRepeat = 74,
    StringReplace = 75,
    // Number & Boolean
    NumberCtor = 80,
    NumberIsNaN = 81,
    NumberIsFinite = 82,
    NumberIsInteger = 83,
    NumberToFixed = 84,
    NumberToString = 85,
    BooleanCtor = 86,
    // Math
    MathAbs = 90,
    MathFloor = 91,
    MathCeil = 92,
    MathRound = 93,
    MathTrunc = 94,
    MathMin = 95,
    MathMax = 96,
    MathSqrt = 97,
    MathPow = 98,
    MathSin = 99,
    MathCos = 100,
    MathLog = 101,
    MathExp = 102,
    MathImul = 103,
    MathClz32 = 104,
    MathRandom = 105,
    // JSON
    JsonParse = 110,
    JsonStringify = 111,
    // Errors
    ErrorCtor = 120,
    TypeErrorCtor = 121,
    RangeErrorCtor = 122,
    ReferenceErrorCtor = 123,
    SyntaxErrorCtor = 124,
    ErrorCaptureStackTrace = 125,
    ErrorToString = 126,
    // Function
    FunctionCtor = 130,
    FunctionCall = 131,
    FunctionApply = 132,
    // Date
    DateNow = 140,
    // TypedArrays & ArrayBuffer
    ArrayBufferCtor = 150,
    Uint8ArrayCtor = 151,
    Int32ArrayCtor = 152,
    Float64ArrayCtor = 153,
    TypedArrayFill = 154,
    TypedArraySubarray = 155,
    TypedArraySet = 156,
    // Internal bound callback & iterator helper
    BoundCallback = 160,
    ReturnThis = 161,
    // RegExp
    RegExpCtor = 170,
    RegExpExec = 171,
    RegExpTest = 172,
    RegExpToString = 173,
    StringMatch = 174,
    StringMatchAll = 175,
    StringSearch = 176,
    // BigInt
    BigIntCtor = 180,
    BigIntToString = 181,
    // Promise & Microtask
    PromiseCtor = 190,
    PromiseResolve = 191,
    PromiseReject = 192,
    PromiseAll = 193,
    PromiseRace = 194,
    PromiseAllSettled = 195,
    PromiseAny = 196,
    PromiseWithResolvers = 197,
    PromiseThen = 198,
    PromiseCatch = 199,
    PromiseFinally = 200,
    QueueMicrotask = 201,
    // Map / Set / WeakMap / WeakSet / Symbol / Proxy / Reflect
    MapCtor = 210,
    MapGet = 211,
    MapSet = 212,
    MapHas = 213,
    MapDelete = 214,
    MapClear = 215,
    MapForEach = 216,
    MapKeys = 217,
    MapValues = 218,
    MapEntries = 219,
    SetCtor = 220,
    SetAdd = 221,
    SetHas = 222,
    SetDelete = 223,
    SetClear = 224,
    SetForEach = 225,
    SetValues = 226,
    SetEntries = 227,
    WeakMapCtor = 230,
    WeakMapGet = 231,
    WeakMapSet = 232,
    WeakMapHas = 233,
    WeakMapDelete = 234,
    WeakSetCtor = 235,
    WeakSetAdd = 236,
    WeakSetHas = 237,
    WeakSetDelete = 238,
    WeakRefCtor = 239,
    SymbolCtor = 240,
    SymbolFor = 241,
    SymbolKeyFor = 242,
    SymbolToString = 243,
    WeakRefDeref = 244,
    ProxyCtor = 245,
    ProxyRevocable = 246,
    ReflectGet = 250,
    ReflectSet = 251,
    ReflectHas = 252,
    ReflectDelete = 253,
    ReflectApply = 254,
    ReflectGetProto = 255,
    ReflectOwnKeys = 256,
    // Extended ES2024 builtins (dispatched in builtins_extra.rs)
    ObjectIsExtensible = 259,
    ObjectIs = 260,
    ObjectSetProto = 261,
    ObjectDefineProp = 262,
    ObjectGetOwnPropDesc = 263,
    ObjectGetOwnPropNames = 264,
    ObjectGetOwnPropSymbols = 265,
    ObjectFromEntries = 266,
    ObjectSeal = 267,
    ObjectIsSealed = 268,
    ObjectPreventExtensions = 269,
    FunctionBind = 270,
    ArrayOf = 271,
    ArrayUnshift = 272,
    ArraySplice = 273,
    ArrayFlat = 274,
    ArrayFlatMap = 275,
    ArrayFindIndex = 276,
    ArrayFindLast = 277,
    ArrayFindLastIndex = 278,
    ArrayAt = 279,
    ArrayToReversed = 280,
    ArrayToSorted = 281,
    ArrayReduceRight = 282,
    ArrayValues = 283,
    ArrayKeys = 284,
    ArrayEntries = 285,
    ArrayCopyWithin = 286,
    StringLastIndexOf = 290,
    StringPadStart = 291,
    StringPadEnd = 292,
    StringTrimStart = 293,
    StringTrimEnd = 294,
    StringAt = 295,
    StringReplaceAll = 296,
    StringConcat = 297,
    StringCodePointAt = 298,
    StringFromCodePoint = 299,
    StringIterator = 300,
    MathTan = 301,
    MathAsin = 302,
    MathAcos = 303,
    MathAtan = 304,
    MathAtan2 = 305,
    MathLog2 = 306,
    MathLog10 = 307,
    MathCbrt = 308,
    MathSign = 309,
    MathHypot = 310,
    DateCtor = 315,
    DateGetTime = 316,
    DateToISOString = 317,
    EncodeURI = 320,
    DecodeURI = 321,
    EncodeURIComponent = 322,
    DecodeURIComponent = 323,
    Int8ArrayCtor = 325,
    Uint8ClampedArrayCtor = 326,
    Int16ArrayCtor = 327,
    Uint16ArrayCtor = 328,
    Uint32ArrayCtor = 329,
    Float32ArrayCtor = 330,
    ArrayBufferIsView = 331,
    StructuredClone = 332,
    Eval = 333,
    // Complete Date.prototype & static Date methods (LLP 0005.005)
    DateUtc = 340,
    DateParse = 341,
    DateGetUtcFullYear = 342,
    DateGetUtcMonth = 343,
    DateGetUtcDate = 344,
    DateGetUtcDay = 345,
    DateGetUtcHours = 346,
    DateGetUtcMinutes = 347,
    DateGetUtcSeconds = 348,
    DateGetUtcMilliseconds = 349,
    DateGetFullYear = 350,
    DateGetMonth = 351,
    DateGetDate = 352,
    DateGetDay = 353,
    DateGetHours = 354,
    DateGetMinutes = 355,
    DateGetSeconds = 356,
    DateGetMilliseconds = 357,
    DateGetTimezoneOffset = 358,
    DateSetTime = 359,
    DateSetUtcMilliseconds = 360,
    DateSetUtcSeconds = 361,
    DateSetUtcMinutes = 362,
    DateSetUtcHours = 363,
    DateSetUtcDate = 364,
    DateSetUtcMonth = 365,
    DateSetUtcFullYear = 366,
    DateSetMilliseconds = 367,
    DateSetSeconds = 368,
    DateSetMinutes = 369,
    DateSetHours = 370,
    DateSetDate = 371,
    DateSetMonth = 372,
    DateSetFullYear = 373,
    DateToUtcString = 374,
    DateToDateString = 375,
    DateToTimeString = 376,
    DateToString = 377,
    DateToJson = 378,
    DateToLocaleString = 379,
    DateToLocaleDateString = 380,
    DateToLocaleTimeString = 381,
    // Zero-cost ES-262 locale fallbacks (delegating to icu4x when `--features intl` is enabled)
    StringLocaleCompare = 382,
    NumberToLocaleString = 383,
    ArrayToLocaleString = 384,
    // Opt-in pure-Rust icu4x Intl (`--features intl`)
    #[cfg(feature = "intl")]
    IntlGetCanonicalLocales = 390,
    #[cfg(feature = "intl")]
    IntlNumberFormatCtor = 391,
    #[cfg(feature = "intl")]
    IntlNumberFormatFormat = 392,
    #[cfg(feature = "intl")]
    IntlNumberFormatResolvedOptions = 393,
    #[cfg(feature = "intl")]
    IntlDateTimeFormatCtor = 394,
    #[cfg(feature = "intl")]
    IntlDateTimeFormatFormat = 395,
    #[cfg(feature = "intl")]
    IntlDateTimeFormatResolvedOptions = 396,
    // Internal OCap #private, HostCapResolve & asset builtins (LLP 0006.004 / 0006.005, reserved 400..=415)
    PrivateBrandNew = 400,
    PrivateBrandInit = 401,
    PrivateBrandGet = 402,
    PrivateBrandHas = 403,
    InternalThrowTypeError = 404,
    HostCapResolve = 405,
    InternalBytesFromHex = 406,
    ObjectRest = 407,
    IsFastArray = 408,
    IteratorNext = 409,
    RegExpLitTest = 410,
    ArrayAppendIterable = 411,
    CallSuper = 412,
    CallSuperSpread = 413,
    CallArgc = 414,
    CallSuperForward = 415,
    // ES2024 DataView, Error subclasses, Object.groupBy, Array/TypedArray non-mutating, & external native dispatch (420..=459)
    DataViewCtor = 420,
    DataViewGetBuffer = 421,
    DataViewGetByteLength = 422,
    DataViewGetByteOffset = 423,
    DataViewGetInt8 = 424,
    DataViewGetUint8 = 425,
    DataViewGetInt16 = 426,
    DataViewGetUint16 = 427,
    DataViewGetInt32 = 428,
    DataViewGetUint32 = 429,
    DataViewGetFloat32 = 430,
    DataViewGetFloat64 = 431,
    DataViewGetBigInt64 = 432,
    DataViewGetBigUint64 = 433,
    DataViewSetInt8 = 434,
    DataViewSetUint8 = 435,
    DataViewSetInt16 = 436,
    DataViewSetUint16 = 437,
    DataViewSetInt32 = 438,
    DataViewSetUint32 = 439,
    DataViewSetFloat32 = 440,
    DataViewSetFloat64 = 441,
    DataViewSetBigInt64 = 442,
    DataViewSetBigUint64 = 443,
    EvalErrorCtor = 444,
    URIErrorCtor = 445,
    ObjectGroupBy = 446,
    ArrayToSpliced = 447,
    ArrayWith = 448,
    TypedArrayToSorted = 449,
    TypedArrayToReversed = 450,
    TypedArrayWith = 451,
    TypedArraySlice = 452,
    NumberIsSafeInteger = 453,
    TypedArrayFrom = 454,
    TypedArrayOf = 455,
    ObjectDefineProps = 456,
    ObjectGetOwnPropDescs = 457,
    ArrayBufferSlice = 458,
    InvokeExternalNative = 459,
    BooleanToString = 460,
    FunctionToString = 461,
    GetNewTarget = 462,
    TypedArrayAt = 463,
    TypedArrayIndexOf = 464,
    TypedArrayLastIndexOf = 465,
    TypedArrayIncludes = 466,
    TypedArrayJoin = 467,
    TypedArrayCopyWithin = 468,
    TypedArrayReverse = 469,
    TypedArraySort = 470,
    TypedArrayForEach = 471,
    TypedArrayMap = 472,
    TypedArrayFilter = 473,
    TypedArrayEvery = 474,
    TypedArraySome = 475,
    TypedArrayFind = 476,
    TypedArrayFindIndex = 477,
    TypedArrayFindLast = 478,
    TypedArrayFindLastIndex = 479,
    TypedArrayReduce = 480,
    TypedArrayReduceRight = 481,
    BigInt64ArrayCtor = 482,
    BigUint64ArrayCtor = 483,
    ArrayLastIndexOf = 484,
    SymbolToPrimitiveFn = 485,
    TypedArrayToStringTag = 486,
    RegExpSymbolMatch = 487,
    RegExpSymbolSplit = 488,
    RegExpFlagsGetter = 489,
    ReturnThisSpecies = 490,
    ObjectProtoPropertyIsEnumerable = 491,
    TypedArrayCtor = 492,
    TypedArrayBufferGetter = 493,
    TypedArrayByteLengthGetter = 494,
    TypedArrayByteOffsetGetter = 495,
    TypedArrayLengthGetter = 496,
    NumberValueOf = 497,
    BooleanValueOf = 498,
    StringValueOf = 499,
    ReflectConstruct = 500,
    ThrowTypeErrorAccessor = 501,
    TagArgumentsObj = 502,
    SetGeneratorProto = 503,
    ObjectProtoIsPrototypeOf = 504,
    ObjectProtoToLocaleString = 505,
    MathAcosh = 506,
    MathAsinh = 507,
    MathAtanh = 508,
    MathCosh = 509,
    MathExpm1 = 510,
    MathFround = 511,
    MathLog1p = 512,
    MathSinh = 513,
    MathTanh = 514,
    NumberToExponential = 515,
    NumberToPrecision = 516,
    BigIntAsIntN = 517,
    BigIntAsUintN = 518,
    BigIntValueOf = 519,
    BigIntToLocaleString = 520,
    ReflectDefineProperty = 521,
    ReflectGetOwnPropertyDescriptor = 522,
    ReflectIsExtensible = 523,
    ReflectPreventExtensions = 524,
    ReflectSetPrototypeOf = 525,
    StringRaw = 526,
    StringIsWellFormed = 527,
    StringToWellFormed = 528,
    MapGroupBy = 529,
    AggregateErrorCtor = 530,
    SymbolValueOf = 531,
    SymbolDescriptionGetter = 532,
    ArrayBufferByteLengthGetter = 533,
    MapSizeGetter = 534,
    SetSizeGetter = 535,
    RegExpSourceGetter = 536,
    RegExpGlobalGetter = 537,
    RegExpIgnoreCaseGetter = 538,
    RegExpMultilineGetter = 539,
    RegExpDotAllGetter = 540,
    RegExpStickyGetter = 541,
    RegExpUnicodeGetter = 542,
    RegExpHasIndicesGetter = 543,
    DateToPrimitive = 544,
    FunctionHasInstance = 545,
    AsyncIteratorReturnThis = 546,
    GeneratorProtoMethod = 547,
    AsyncGeneratorProtoMethod = 548,
    ToPropertyKey = 549,
    BigIntStep = 550,
    RegExpSymbolReplace = 551,
    RegExpSymbolSearch = 552,
    RegExpSymbolMatchAll = 553,
    RegExpStringIterNext = 554,
    PromiseCapExecutor = 555,
    PromiseFinallyHandler = 556,
    PromiseCombCallback = 557,
    TypedArrayToLocaleString = 558,
    ObjectProtoValueOf = 559,
    TypedArrayValues = 560,
    TypedArrayKeys = 561,
    TypedArrayEntries = 562,
    SetFunctionName = 563,
    ArrayToString = 564,
    CacheTemplateObject = 565,
    WebApi = 566,
    ArrayBufferProtoOp = 567,
    ForInKeys = 568,
    StringSubstr = 569,
    HardenExportGraph = 570,
    AsyncAllocPromise = 571,
    AsyncResolveTryFast = 572,
    AsyncReject = 573,
    AsyncAwaitTryFast = 574,
    IterOpen = 575,
    IterStep = 576,
    IterClose = 577,
    IterCloseSuppress = 578,
    IterRest = 579,
    DefinePropFast = 580,
    CheckNotNullish = 581,
}

impl BuiltinId {
    pub fn from_u32(v: u32) -> Self {
        match v {
            1 => Self::Print,
            2 => Self::NowMs,
            3 => Self::ParseInt,
            4 => Self::ParseFloat,
            5 => Self::GlobalIsNaN,
            6 => Self::GlobalIsFinite,
            7 => Self::InvokeHostCap,
            10 => Self::ObjectCtor,
            11 => Self::ObjectKeys,
            12 => Self::ObjectValues,
            13 => Self::ObjectEntries,
            14 => Self::ObjectAssign,
            15 => Self::ObjectCreate,
            16 => Self::ObjectFreeze,
            17 => Self::ObjectIsFrozen,
            18 => Self::ObjectGetProto,
            19 => Self::ObjectHasOwn,
            20 => Self::ObjectProtoHasOwn,
            21 => Self::ObjectProtoToString,
            30 => Self::ArrayCtor,
            31 => Self::ArrayIsArray,
            32 => Self::ArrayFrom,
            33 => Self::ArrayPush,
            34 => Self::ArrayPop,
            35 => Self::ArraySlice,
            36 => Self::ArrayJoin,
            37 => Self::ArrayIndexOf,
            38 => Self::ArrayIncludes,
            39 => Self::ArrayMap,
            40 => Self::ArrayFilter,
            41 => Self::ArrayReduce,
            42 => Self::ArrayForEach,
            43 => Self::ArraySome,
            44 => Self::ArrayEvery,
            45 => Self::ArrayFind,
            46 => Self::ArrayConcat,
            47 => Self::ArrayReverse,
            48 => Self::ArrayFill,
            49 => Self::ArrayShift,
            50 => Self::ArraySort,
            60 => Self::StringCtor,
            61 => Self::StringFromCharCode,
            62 => Self::StringSlice,
            63 => Self::StringSubstring,
            64 => Self::StringIndexOf,
            65 => Self::StringIncludes,
            66 => Self::StringStartsWith,
            67 => Self::StringEndsWith,
            68 => Self::StringSplit,
            69 => Self::StringTrim,
            70 => Self::StringToLower,
            71 => Self::StringToUpper,
            72 => Self::StringCharAt,
            73 => Self::StringCharCodeAt,
            74 => Self::StringRepeat,
            75 => Self::StringReplace,
            80 => Self::NumberCtor,
            81 => Self::NumberIsNaN,
            82 => Self::NumberIsFinite,
            83 => Self::NumberIsInteger,
            84 => Self::NumberToFixed,
            85 => Self::NumberToString,
            86 => Self::BooleanCtor,
            90 => Self::MathAbs,
            91 => Self::MathFloor,
            92 => Self::MathCeil,
            93 => Self::MathRound,
            94 => Self::MathTrunc,
            95 => Self::MathMin,
            96 => Self::MathMax,
            97 => Self::MathSqrt,
            98 => Self::MathPow,
            99 => Self::MathSin,
            100 => Self::MathCos,
            101 => Self::MathLog,
            102 => Self::MathExp,
            103 => Self::MathImul,
            104 => Self::MathClz32,
            105 => Self::MathRandom,
            110 => Self::JsonParse,
            111 => Self::JsonStringify,
            120 => Self::ErrorCtor,
            121 => Self::TypeErrorCtor,
            122 => Self::RangeErrorCtor,
            123 => Self::ReferenceErrorCtor,
            124 => Self::SyntaxErrorCtor,
            125 => Self::ErrorCaptureStackTrace,
            126 => Self::ErrorToString,
            130 => Self::FunctionCtor,
            131 => Self::FunctionCall,
            132 => Self::FunctionApply,
            140 => Self::DateNow,
            150 => Self::ArrayBufferCtor,
            151 => Self::Uint8ArrayCtor,
            152 => Self::Int32ArrayCtor,
            153 => Self::Float64ArrayCtor,
            154 => Self::TypedArrayFill,
            155 => Self::TypedArraySubarray,
            156 => Self::TypedArraySet,
            160 => Self::BoundCallback,
            161 => Self::ReturnThis,
            170 => Self::RegExpCtor,
            171 => Self::RegExpExec,
            172 => Self::RegExpTest,
            173 => Self::RegExpToString,
            174 => Self::StringMatch,
            175 => Self::StringMatchAll,
            176 => Self::StringSearch,
            180 => Self::BigIntCtor,
            181 => Self::BigIntToString,
            190 => Self::PromiseCtor,
            191 => Self::PromiseResolve,
            192 => Self::PromiseReject,
            193 => Self::PromiseAll,
            194 => Self::PromiseRace,
            195 => Self::PromiseAllSettled,
            196 => Self::PromiseAny,
            197 => Self::PromiseWithResolvers,
            198 => Self::PromiseThen,
            199 => Self::PromiseCatch,
            200 => Self::PromiseFinally,
            201 => Self::QueueMicrotask,
            210 => Self::MapCtor,
            211 => Self::MapGet,
            212 => Self::MapSet,
            213 => Self::MapHas,
            214 => Self::MapDelete,
            215 => Self::MapClear,
            216 => Self::MapForEach,
            217 => Self::MapKeys,
            218 => Self::MapValues,
            219 => Self::MapEntries,
            220 => Self::SetCtor,
            221 => Self::SetAdd,
            222 => Self::SetHas,
            223 => Self::SetDelete,
            224 => Self::SetClear,
            225 => Self::SetForEach,
            226 => Self::SetValues,
            227 => Self::SetEntries,
            230 => Self::WeakMapCtor,
            231 => Self::WeakMapGet,
            232 => Self::WeakMapSet,
            233 => Self::WeakMapHas,
            234 => Self::WeakMapDelete,
            235 => Self::WeakSetCtor,
            236 => Self::WeakSetAdd,
            237 => Self::WeakSetHas,
            238 => Self::WeakSetDelete,
            239 => Self::WeakRefCtor,
            240 => Self::SymbolCtor,
            241 => Self::SymbolFor,
            242 => Self::SymbolKeyFor,
            243 => Self::SymbolToString,
            244 => Self::WeakRefDeref,
            245 => Self::ProxyCtor,
            246 => Self::ProxyRevocable,
            250 => Self::ReflectGet,
            251 => Self::ReflectSet,
            252 => Self::ReflectHas,
            253 => Self::ReflectDelete,
            254 => Self::ReflectApply,
            255 => Self::ReflectGetProto,
            256 => Self::ReflectOwnKeys,
            259 => Self::ObjectIsExtensible,
            260 => Self::ObjectIs,
            261 => Self::ObjectSetProto,
            262 => Self::ObjectDefineProp,
            263 => Self::ObjectGetOwnPropDesc,
            264 => Self::ObjectGetOwnPropNames,
            265 => Self::ObjectGetOwnPropSymbols,
            266 => Self::ObjectFromEntries,
            267 => Self::ObjectSeal,
            268 => Self::ObjectIsSealed,
            269 => Self::ObjectPreventExtensions,
            270 => Self::FunctionBind,
            271 => Self::ArrayOf,
            272 => Self::ArrayUnshift,
            273 => Self::ArraySplice,
            274 => Self::ArrayFlat,
            275 => Self::ArrayFlatMap,
            276 => Self::ArrayFindIndex,
            277 => Self::ArrayFindLast,
            278 => Self::ArrayFindLastIndex,
            279 => Self::ArrayAt,
            280 => Self::ArrayToReversed,
            281 => Self::ArrayToSorted,
            282 => Self::ArrayReduceRight,
            283 => Self::ArrayValues,
            284 => Self::ArrayKeys,
            285 => Self::ArrayEntries,
            286 => Self::ArrayCopyWithin,
            290 => Self::StringLastIndexOf,
            291 => Self::StringPadStart,
            292 => Self::StringPadEnd,
            293 => Self::StringTrimStart,
            294 => Self::StringTrimEnd,
            295 => Self::StringAt,
            296 => Self::StringReplaceAll,
            297 => Self::StringConcat,
            298 => Self::StringCodePointAt,
            299 => Self::StringFromCodePoint,
            300 => Self::StringIterator,
            301 => Self::MathTan,
            302 => Self::MathAsin,
            303 => Self::MathAcos,
            304 => Self::MathAtan,
            305 => Self::MathAtan2,
            306 => Self::MathLog2,
            307 => Self::MathLog10,
            308 => Self::MathCbrt,
            309 => Self::MathSign,
            310 => Self::MathHypot,
            315 => Self::DateCtor,
            316 => Self::DateGetTime,
            317 => Self::DateToISOString,
            320 => Self::EncodeURI,
            321 => Self::DecodeURI,
            322 => Self::EncodeURIComponent,
            323 => Self::DecodeURIComponent,
            325 => Self::Int8ArrayCtor,
            326 => Self::Uint8ClampedArrayCtor,
            327 => Self::Int16ArrayCtor,
            328 => Self::Uint16ArrayCtor,
            329 => Self::Uint32ArrayCtor,
            330 => Self::Float32ArrayCtor,
            331 => Self::ArrayBufferIsView,
            332 => Self::StructuredClone,
            333 => Self::Eval,
            340 => Self::DateUtc,
            341 => Self::DateParse,
            342 => Self::DateGetUtcFullYear,
            343 => Self::DateGetUtcMonth,
            344 => Self::DateGetUtcDate,
            345 => Self::DateGetUtcDay,
            346 => Self::DateGetUtcHours,
            347 => Self::DateGetUtcMinutes,
            348 => Self::DateGetUtcSeconds,
            349 => Self::DateGetUtcMilliseconds,
            350 => Self::DateGetFullYear,
            351 => Self::DateGetMonth,
            352 => Self::DateGetDate,
            353 => Self::DateGetDay,
            354 => Self::DateGetHours,
            355 => Self::DateGetMinutes,
            356 => Self::DateGetSeconds,
            357 => Self::DateGetMilliseconds,
            358 => Self::DateGetTimezoneOffset,
            359 => Self::DateSetTime,
            360 => Self::DateSetUtcMilliseconds,
            361 => Self::DateSetUtcSeconds,
            362 => Self::DateSetUtcMinutes,
            363 => Self::DateSetUtcHours,
            364 => Self::DateSetUtcDate,
            365 => Self::DateSetUtcMonth,
            366 => Self::DateSetUtcFullYear,
            367 => Self::DateSetMilliseconds,
            368 => Self::DateSetSeconds,
            369 => Self::DateSetMinutes,
            370 => Self::DateSetHours,
            371 => Self::DateSetDate,
            372 => Self::DateSetMonth,
            373 => Self::DateSetFullYear,
            374 => Self::DateToUtcString,
            375 => Self::DateToDateString,
            376 => Self::DateToTimeString,
            377 => Self::DateToString,
            378 => Self::DateToJson,
            379 => Self::DateToLocaleString,
            380 => Self::DateToLocaleDateString,
            381 => Self::DateToLocaleTimeString,
            382 => Self::StringLocaleCompare,
            383 => Self::NumberToLocaleString,
            384 => Self::ArrayToLocaleString,
            #[cfg(feature = "intl")]
            390 => Self::IntlGetCanonicalLocales,
            #[cfg(feature = "intl")]
            391 => Self::IntlNumberFormatCtor,
            #[cfg(feature = "intl")]
            392 => Self::IntlNumberFormatFormat,
            #[cfg(feature = "intl")]
            393 => Self::IntlNumberFormatResolvedOptions,
            #[cfg(feature = "intl")]
            394 => Self::IntlDateTimeFormatCtor,
            #[cfg(feature = "intl")]
            395 => Self::IntlDateTimeFormatFormat,
            #[cfg(feature = "intl")]
            396 => Self::IntlDateTimeFormatResolvedOptions,
            400 => Self::PrivateBrandNew,
            401 => Self::PrivateBrandInit,
            402 => Self::PrivateBrandGet,
            403 => Self::PrivateBrandHas,
            404 => Self::InternalThrowTypeError,
            405 => Self::HostCapResolve,
            406 => Self::InternalBytesFromHex,
            407 => Self::ObjectRest,
            408 => Self::IsFastArray,
            409 => Self::IteratorNext,
            410 => Self::RegExpLitTest,
            411 => Self::ArrayAppendIterable,
            412 => Self::CallSuper,
            413 => Self::CallSuperSpread,
            414 => Self::CallArgc,
            415 => Self::CallSuperForward,
            420 => Self::DataViewCtor,
            421 => Self::DataViewGetBuffer,
            422 => Self::DataViewGetByteLength,
            423 => Self::DataViewGetByteOffset,
            424 => Self::DataViewGetInt8,
            425 => Self::DataViewGetUint8,
            426 => Self::DataViewGetInt16,
            427 => Self::DataViewGetUint16,
            428 => Self::DataViewGetInt32,
            429 => Self::DataViewGetUint32,
            430 => Self::DataViewGetFloat32,
            431 => Self::DataViewGetFloat64,
            432 => Self::DataViewGetBigInt64,
            433 => Self::DataViewGetBigUint64,
            434 => Self::DataViewSetInt8,
            435 => Self::DataViewSetUint8,
            436 => Self::DataViewSetInt16,
            437 => Self::DataViewSetUint16,
            438 => Self::DataViewSetInt32,
            439 => Self::DataViewSetUint32,
            440 => Self::DataViewSetFloat32,
            441 => Self::DataViewSetFloat64,
            442 => Self::DataViewSetBigInt64,
            443 => Self::DataViewSetBigUint64,
            444 => Self::EvalErrorCtor,
            445 => Self::URIErrorCtor,
            446 => Self::ObjectGroupBy,
            447 => Self::ArrayToSpliced,
            448 => Self::ArrayWith,
            449 => Self::TypedArrayToSorted,
            450 => Self::TypedArrayToReversed,
            451 => Self::TypedArrayWith,
            452 => Self::TypedArraySlice,
            453 => Self::NumberIsSafeInteger,
            454 => Self::TypedArrayFrom,
            455 => Self::TypedArrayOf,
            456 => Self::ObjectDefineProps,
            457 => Self::ObjectGetOwnPropDescs,
            458 => Self::ArrayBufferSlice,
            459 => Self::InvokeExternalNative,
            460 => Self::BooleanToString,
            461 => Self::FunctionToString,
            462 => Self::GetNewTarget,
            463 => Self::TypedArrayAt,
            464 => Self::TypedArrayIndexOf,
            465 => Self::TypedArrayLastIndexOf,
            466 => Self::TypedArrayIncludes,
            467 => Self::TypedArrayJoin,
            468 => Self::TypedArrayCopyWithin,
            469 => Self::TypedArrayReverse,
            470 => Self::TypedArraySort,
            471 => Self::TypedArrayForEach,
            472 => Self::TypedArrayMap,
            473 => Self::TypedArrayFilter,
            474 => Self::TypedArrayEvery,
            475 => Self::TypedArraySome,
            476 => Self::TypedArrayFind,
            477 => Self::TypedArrayFindIndex,
            478 => Self::TypedArrayFindLast,
            479 => Self::TypedArrayFindLastIndex,
            480 => Self::TypedArrayReduce,
            481 => Self::TypedArrayReduceRight,
            482 => Self::BigInt64ArrayCtor,
            483 => Self::BigUint64ArrayCtor,
            484 => Self::ArrayLastIndexOf,
            485 => Self::SymbolToPrimitiveFn,
            486 => Self::TypedArrayToStringTag,
            487 => Self::RegExpSymbolMatch,
            488 => Self::RegExpSymbolSplit,
            489 => Self::RegExpFlagsGetter,
            490 => Self::ReturnThisSpecies,
            491 => Self::ObjectProtoPropertyIsEnumerable,
            492 => Self::TypedArrayCtor,
            493 => Self::TypedArrayBufferGetter,
            494 => Self::TypedArrayByteLengthGetter,
            495 => Self::TypedArrayByteOffsetGetter,
            496 => Self::TypedArrayLengthGetter,
            497 => Self::NumberValueOf,
            498 => Self::BooleanValueOf,
            499 => Self::StringValueOf,
            500 => Self::ReflectConstruct,
            501 => Self::ThrowTypeErrorAccessor,
            502 => Self::TagArgumentsObj,
            503 => Self::SetGeneratorProto,
            504 => Self::ObjectProtoIsPrototypeOf,
            505 => Self::ObjectProtoToLocaleString,
            506 => Self::MathAcosh,
            507 => Self::MathAsinh,
            508 => Self::MathAtanh,
            509 => Self::MathCosh,
            510 => Self::MathExpm1,
            511 => Self::MathFround,
            512 => Self::MathLog1p,
            513 => Self::MathSinh,
            514 => Self::MathTanh,
            515 => Self::NumberToExponential,
            516 => Self::NumberToPrecision,
            517 => Self::BigIntAsIntN,
            518 => Self::BigIntAsUintN,
            519 => Self::BigIntValueOf,
            520 => Self::BigIntToLocaleString,
            521 => Self::ReflectDefineProperty,
            522 => Self::ReflectGetOwnPropertyDescriptor,
            523 => Self::ReflectIsExtensible,
            524 => Self::ReflectPreventExtensions,
            525 => Self::ReflectSetPrototypeOf,
            526 => Self::StringRaw,
            527 => Self::StringIsWellFormed,
            528 => Self::StringToWellFormed,
            529 => Self::MapGroupBy,
            530 => Self::AggregateErrorCtor,
            531 => Self::SymbolValueOf,
            532 => Self::SymbolDescriptionGetter,
            533 => Self::ArrayBufferByteLengthGetter,
            534 => Self::MapSizeGetter,
            535 => Self::SetSizeGetter,
            536 => Self::RegExpSourceGetter,
            537 => Self::RegExpGlobalGetter,
            538 => Self::RegExpIgnoreCaseGetter,
            539 => Self::RegExpMultilineGetter,
            540 => Self::RegExpDotAllGetter,
            541 => Self::RegExpStickyGetter,
            542 => Self::RegExpUnicodeGetter,
            543 => Self::RegExpHasIndicesGetter,
            544 => Self::DateToPrimitive,
            545 => Self::FunctionHasInstance,
            546 => Self::AsyncIteratorReturnThis,
            547 => Self::GeneratorProtoMethod,
            548 => Self::AsyncGeneratorProtoMethod,
            549 => Self::ToPropertyKey,
            550 => Self::BigIntStep,
            551 => Self::RegExpSymbolReplace,
            552 => Self::RegExpSymbolSearch,
            553 => Self::RegExpSymbolMatchAll,
            554 => Self::RegExpStringIterNext,
            555 => Self::PromiseCapExecutor,
            556 => Self::PromiseFinallyHandler,
            557 => Self::PromiseCombCallback,
            558 => Self::TypedArrayToLocaleString,
            559 => Self::ObjectProtoValueOf,
            560 => Self::TypedArrayValues,
            561 => Self::TypedArrayKeys,
            562 => Self::TypedArrayEntries,
            563 => Self::SetFunctionName,
            564 => Self::ArrayToString,
            565 => Self::CacheTemplateObject,
            566 => Self::WebApi,
            567 => Self::ArrayBufferProtoOp,
            568 => Self::ForInKeys,
            569 => Self::StringSubstr,
            570 => Self::HardenExportGraph,
            571 => Self::AsyncAllocPromise,
            572 => Self::AsyncResolveTryFast,
            573 => Self::AsyncReject,
            574 => Self::AsyncAwaitTryFast,
            575 => Self::IterOpen,
            576 => Self::IterStep,
            577 => Self::IterClose,
            578 => Self::IterCloseSuppress,
            579 => Self::IterRest,
            580 => Self::DefinePropFast,
            581 => Self::CheckNotNullish,
            _ => Self::Noop,
        }
    }

    /// ECMAScript spec `.length` for built-in functions.
    #[inline]
    pub fn spec_length(self) -> u8 {
        match self {
            Self::ObjectCtor
            | Self::ObjectKeys
            | Self::ObjectValues
            | Self::ObjectEntries
            | Self::ObjectFreeze
            | Self::ObjectIsFrozen
            | Self::ObjectSeal
            | Self::ObjectIsSealed
            | Self::ObjectPreventExtensions
            | Self::ObjectIsExtensible
            | Self::ObjectGetProto
            | Self::ObjectGetOwnPropNames
            | Self::ObjectGetOwnPropSymbols
            | Self::ObjectGetOwnPropDescs
            | Self::ObjectFromEntries
            | Self::ObjectProtoHasOwn
            | Self::ObjectProtoPropertyIsEnumerable
            | Self::ObjectProtoIsPrototypeOf
            | Self::FunctionCall
            | Self::FunctionBind
            | Self::ArrayCtor
            | Self::ArrayIsArray
            | Self::ArrayFrom
            | Self::ArrayPush
            | Self::ArrayUnshift
            | Self::ArrayJoin
            | Self::ArrayIncludes
            | Self::ArrayIndexOf
            | Self::ArrayLastIndexOf
            | Self::ArrayMap
            | Self::ArrayFilter
            | Self::ArrayReduce
            | Self::ArrayReduceRight
            | Self::ArrayForEach
            | Self::ArraySome
            | Self::ArrayEvery
            | Self::ArrayFind
            | Self::ArrayFindIndex
            | Self::ArrayFindLast
            | Self::ArrayFindLastIndex
            | Self::ArrayConcat
            | Self::ArrayFill
            | Self::ArraySort
            | Self::ArrayFlatMap
            | Self::ArrayAt
            | Self::ArrayToSorted
            | Self::StringCtor
            | Self::StringFromCharCode
            | Self::StringFromCodePoint
            | Self::StringRaw
            | Self::StringIndexOf
            | Self::StringLastIndexOf
            | Self::StringIncludes
            | Self::StringStartsWith
            | Self::StringEndsWith
            | Self::StringCharAt
            | Self::StringCharCodeAt
            | Self::StringCodePointAt
            | Self::StringAt
            | Self::StringRepeat
            | Self::StringConcat
            | Self::StringMatch
            | Self::StringMatchAll
            | Self::StringSearch
            | Self::StringPadStart
            | Self::StringPadEnd
            | Self::StringLocaleCompare
            | Self::NumberCtor
            | Self::NumberIsNaN
            | Self::NumberIsFinite
            | Self::NumberIsInteger
            | Self::NumberIsSafeInteger
            | Self::NumberToPrecision
            | Self::BooleanCtor
            | Self::BigIntCtor
            | Self::MathAbs
            | Self::MathFloor
            | Self::MathCeil
            | Self::MathRound
            | Self::MathTrunc
            | Self::MathSqrt
            | Self::MathSin
            | Self::MathCos
            | Self::MathTan
            | Self::MathAsin
            | Self::MathAcos
            | Self::MathAtan
            | Self::MathLog
            | Self::MathLog2
            | Self::MathLog10
            | Self::MathLog1p
            | Self::MathExp
            | Self::MathExpm1
            | Self::MathCbrt
            | Self::MathSign
            | Self::MathClz32
            | Self::MathAcosh
            | Self::MathAsinh
            | Self::MathAtanh
            | Self::MathCosh
            | Self::MathFround
            | Self::MathSinh
            | Self::MathTanh
            | Self::ErrorCtor
            | Self::TypeErrorCtor
            | Self::RangeErrorCtor
            | Self::ReferenceErrorCtor
            | Self::SyntaxErrorCtor
            | Self::EvalErrorCtor
            | Self::URIErrorCtor
            | Self::FunctionCtor
            | Self::ArrayBufferCtor
            | Self::ArrayBufferIsView
            | Self::DataViewCtor
            | Self::DataViewGetInt8
            | Self::DataViewGetUint8
            | Self::DataViewGetInt16
            | Self::DataViewGetUint16
            | Self::DataViewGetInt32
            | Self::DataViewGetUint32
            | Self::DataViewGetFloat32
            | Self::DataViewGetFloat64
            | Self::DataViewGetBigInt64
            | Self::DataViewGetBigUint64
            | Self::TypedArrayFrom
            | Self::TypedArrayFill
            | Self::TypedArraySet
            | Self::TypedArrayAt
            | Self::TypedArrayIndexOf
            | Self::TypedArrayLastIndexOf
            | Self::TypedArrayIncludes
            | Self::TypedArrayJoin
            | Self::TypedArraySort
            | Self::TypedArrayForEach
            | Self::TypedArrayMap
            | Self::TypedArrayFilter
            | Self::TypedArrayEvery
            | Self::TypedArraySome
            | Self::TypedArrayFind
            | Self::TypedArrayFindIndex
            | Self::TypedArrayFindLast
            | Self::TypedArrayFindLastIndex
            | Self::TypedArrayReduce
            | Self::TypedArrayReduceRight
            | Self::TypedArrayToSorted
            | Self::RegExpExec
            | Self::RegExpTest
            | Self::RegExpSymbolMatch
            | Self::RegExpSymbolSearch
            | Self::PromiseFinallyHandler
            | Self::PromiseCombCallback
            | Self::RegExpSymbolMatchAll
            | Self::PromiseCtor
            | Self::PromiseResolve
            | Self::PromiseReject
            | Self::PromiseAll
            | Self::PromiseRace
            | Self::PromiseAllSettled
            | Self::PromiseAny
            | Self::PromiseCatch
            | Self::PromiseFinally
            | Self::SetDelete
            | Self::SetAdd
            | Self::SetHas
            | Self::SetForEach
            | Self::MapGet
            | Self::MapHas
            | Self::MapDelete
            | Self::MapForEach
            | Self::WeakMapGet
            | Self::WeakMapHas
            | Self::WeakMapDelete
            | Self::WeakSetAdd
            | Self::WeakSetHas
            | Self::WeakSetDelete
            | Self::WeakRefCtor
            | Self::SymbolFor
            | Self::SymbolKeyFor
            | Self::SymbolToPrimitiveFn
            | Self::ReflectGetProto
            | Self::ReflectOwnKeys
            | Self::ReflectIsExtensible
            | Self::ReflectPreventExtensions
            | Self::ParseFloat
            | Self::GlobalIsNaN
            | Self::GlobalIsFinite
            | Self::EncodeURI
            | Self::DecodeURI
            | Self::EncodeURIComponent
            | Self::DecodeURIComponent
            | Self::Eval
            | Self::DateParse
            | Self::DateSetTime
            | Self::DateSetMilliseconds
            | Self::DateSetUtcMilliseconds
            | Self::DateSetDate
            | Self::DateSetUtcDate
            | Self::DateToPrimitive
            | Self::FunctionHasInstance
            | Self::GeneratorProtoMethod
            | Self::AsyncGeneratorProtoMethod
            | Self::DateToJson
            | Self::NumberToExponential
            | Self::NumberToFixed
            | Self::NumberToString => 1,
            Self::ObjectAssign
            | Self::ObjectCreate
            | Self::ObjectDefineProps
            | Self::ObjectGetOwnPropDesc
            | Self::ObjectHasOwn
            | Self::ObjectIs
            | Self::ObjectSetProto
            | Self::ObjectGroupBy
            | Self::MapGroupBy
            | Self::FunctionApply
            | Self::ArraySlice
            | Self::ArraySplice
            | Self::ArrayCopyWithin
            | Self::ArrayWith
            | Self::ArrayToSpliced
            | Self::StringSlice
            | Self::StringSubstring
            | Self::StringSubstr
            | Self::StringSplit
            | Self::StringReplace
            | Self::StringReplaceAll
            | Self::MathMin
            | Self::MathMax
            | Self::MathPow
            | Self::MathImul
            | Self::MathAtan2
            | Self::MathHypot
            | Self::BigIntAsIntN
            | Self::BigIntAsUintN
            | Self::AggregateErrorCtor
            | Self::ArrayBufferSlice
            | Self::TypedArraySubarray
            | Self::TypedArraySlice
            | Self::TypedArrayCopyWithin
            | Self::TypedArrayWith
            | Self::DataViewSetInt8
            | Self::DataViewSetUint8
            | Self::DataViewSetInt16
            | Self::DataViewSetUint16
            | Self::DataViewSetInt32
            | Self::DataViewSetUint32
            | Self::DataViewSetFloat32
            | Self::DataViewSetFloat64
            | Self::DataViewSetBigInt64
            | Self::DataViewSetBigUint64
            | Self::ProxyCtor
            | Self::ProxyRevocable
            | Self::RegExpCtor
            | Self::RegExpSymbolSplit
            | Self::PromiseCapExecutor
            | Self::RegExpSymbolReplace
            | Self::PromiseThen
            | Self::MapSet
            | Self::WeakMapSet
            | Self::ReflectGet
            | Self::ReflectHas
            | Self::ReflectDelete
            | Self::ReflectGetOwnPropertyDescriptor
            | Self::ReflectSetPrototypeOf
            | Self::ReflectConstruct
            | Self::JsonParse
            | Self::ParseInt
            | Self::DateSetSeconds
            | Self::DateSetUtcSeconds
            | Self::DateSetMonth
            | Self::DateSetUtcMonth => 2,
            Self::ObjectDefineProp
            | Self::Uint8ArrayCtor
            | Self::Int32ArrayCtor
            | Self::Float64ArrayCtor
            | Self::Int8ArrayCtor
            | Self::Uint8ClampedArrayCtor
            | Self::Int16ArrayCtor
            | Self::Uint16ArrayCtor
            | Self::Uint32ArrayCtor
            | Self::Float32ArrayCtor
            | Self::BigInt64ArrayCtor
            | Self::BigUint64ArrayCtor
            | Self::ReflectSet
            | Self::ReflectApply
            | Self::ReflectDefineProperty
            | Self::JsonStringify
            | Self::DateSetMinutes
            | Self::DateSetUtcMinutes
            | Self::DateSetFullYear
            | Self::DateSetUtcFullYear => 3,
            Self::DateSetHours | Self::DateSetUtcHours => 4,
            Self::DateCtor | Self::DateUtc => 7,
            _ => 0,
        }
    }

    /// Returns `true` iff this builtin is an ECMAScript constructor callable via `new`.
    #[inline]
    pub fn is_constructor(self, bound_cap: u32) -> bool {
        let _ = bound_cap;
        match self {
            Self::ObjectCtor
            | Self::ArrayCtor
            | Self::StringCtor
            | Self::NumberCtor
            | Self::BooleanCtor
            | Self::ErrorCtor
            | Self::TypeErrorCtor
            | Self::RangeErrorCtor
            | Self::ReferenceErrorCtor
            | Self::SyntaxErrorCtor
            | Self::EvalErrorCtor
            | Self::URIErrorCtor
            | Self::AggregateErrorCtor
            | Self::FunctionCtor
            | Self::ArrayBufferCtor
            | Self::DataViewCtor
            | Self::Uint8ArrayCtor
            | Self::Int32ArrayCtor
            | Self::Float64ArrayCtor
            | Self::Int8ArrayCtor
            | Self::Uint8ClampedArrayCtor
            | Self::Int16ArrayCtor
            | Self::Uint16ArrayCtor
            | Self::Uint32ArrayCtor
            | Self::Float32ArrayCtor
            | Self::BigInt64ArrayCtor
            | Self::BigUint64ArrayCtor
            | Self::RegExpCtor
            | Self::PromiseCtor
            | Self::MapCtor
            | Self::SetCtor
            | Self::WeakMapCtor
            | Self::WeakSetCtor
            | Self::WeakRefCtor
            | Self::ProxyCtor
            | Self::DateCtor
            | Self::BoundCallback
            | Self::InvokeHostCap
            | Self::InvokeExternalNative => true,
            #[cfg(feature = "intl")]
            Self::IntlNumberFormatCtor | Self::IntlDateTimeFormatCtor => true,
            #[cfg(feature = "web-apis")]
            Self::WebApi => matches!(bound_cap, 1 | 4 | 10 | 30 | 40),
            _ => false,
        }
    }

    /// Returns `true` iff ES2024 requires this constructor to be called with `new`.
    #[inline]
    pub fn requires_new(self) -> bool {
        matches!(
            self,
            Self::ArrayBufferCtor
                | Self::DataViewCtor
                | Self::TypedArrayCtor
                | Self::Uint8ArrayCtor
                | Self::Int32ArrayCtor
                | Self::Float64ArrayCtor
                | Self::Int8ArrayCtor
                | Self::Uint8ClampedArrayCtor
                | Self::Int16ArrayCtor
                | Self::Uint16ArrayCtor
                | Self::Uint32ArrayCtor
                | Self::Float32ArrayCtor
                | Self::BigInt64ArrayCtor
                | Self::BigUint64ArrayCtor
                | Self::MapCtor
                | Self::SetCtor
                | Self::WeakMapCtor
                | Self::WeakSetCtor
                | Self::WeakRefCtor
                | Self::ProxyCtor
                | Self::PromiseCtor
        )
    }
}
