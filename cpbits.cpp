// Bitwise Helpers | O(1) unless noted | 0-indexed bits (0 = LSB), non-negative ll
// INSERT: ABOVE solve()

// --- 1. Single Bit ---
inline bool hasBit(ll x, int k)            { return (x >> k) & 1LL; }
inline ll   setBit(ll x, int k)            { return x | (1LL << k); }
inline ll   clearBit(ll x, int k)          { return x & ~(1LL << k); }
inline ll   toggleBit(ll x, int k)         { return x ^ (1LL << k); }
inline ll   assignBit(ll x, int k, bool v) { return v ? setBit(x, k) : clearBit(x, k); }

// --- 2. Counts & Scanning (safe on x == 0) ---
inline int  popcnt(ll x)                   { return __builtin_popcountll(x); }
inline int  parity(ll x)                   { return __builtin_parityll(x); }    // popcnt(x) % 2
inline int  lsb(ll x)                      { return x ? __builtin_ctzll(x) : -1; }      // index of lowest 1
inline int  msb(ll x)                      { return x ? 63 - __builtin_clzll(x) : -1; } // index of highest 1
inline int  bitLen(ll x)                   { return x ? 64 - __builtin_clzll(x) : 0; }  // #bits needed (0 -> 0)
inline int  trailOnes(ll x)                { unsigned long long y = ~x; return y ? __builtin_ctzll(y) : 64; }

// --- 3. Lowest / Highest Bit Manipulation ---
inline ll   lowbit(ll x)                   { return x & -x; }                   // value of lowest 1 (2^k)
inline ll   highbit(ll x)                  { return x ? (1LL << msb(x)) : 0LL; }// value of highest 1 (2^k)
inline ll   clearLowbit(ll x)              { return x & (x - 1); }              // turn off lowest 1
inline ll   clearHighbit(ll x)             { return x ? (x ^ (1LL << msb(x))) : 0LL; }
inline ll   lowZeroBit(ll x)               { return ~x & (x + 1); }             // value of lowest 0 (2^k)
inline ll   setLowZero(ll x)               { return x | (x + 1); }              // turn on lowest 0
inline ll   clearTrailOnes(ll x)           { return x & (x + 1); }              // turn off all trailing 1s

// --- 4. Masks, Prefixes, Suffixes & Bit Ranges [l..r] ---
inline ll   lowMask(int k)                 { return k <= 0 ? 0LL : (k >= 63 ? LLONG_MAX : ((1LL << k) - 1)); } // bits [0..k-1] = 1
inline ll   rangeMask(int l, int r)        { return l > r ? 0LL : (lowMask(r - l + 1) << l); }                 // bits [l..r] = 1

inline ll   keepLow(ll x, int k)           { return x & lowMask(k); }           // suffix: keep bits [0..k-1] (= x % 2^k)
inline ll   clearLow(ll x, int k)          { return x & ~lowMask(k); }          // prefix in place: zero bits [0..k-1]
inline ll   dropLow(ll x, int k)           { return x >> k; }                   // prefix shifted down: bits >= k
inline ll   topK(ll x, int k, int B)       { return x >> (B - k); }             // top k bits of a B-bit integer

inline ll   getRange(ll x, int l, int r)   { return l > r ? 0LL : ((x >> l) & lowMask(r - l + 1)); }
inline ll   setRange(ll x, int l, int r)   { return x | rangeMask(l, r); }
inline ll   clearRange(ll x, int l, int r) { return x & ~rangeMask(l, r); }
inline ll   toggleRange(ll x, int l, int r){ return x ^ rangeMask(l, r); }

inline bool samePrefix(ll x, ll y, int b)  { return (x >> b) == (y >> b); }     // bits >= b match
inline bool sameSuffix(ll x, ll y, int k)  { return ((x ^ y) & lowMask(k)) == 0;// bits [0..k-1] match
}
inline int  diffMsb(ll x, ll y)            { return msb(x ^ y); }               // highest differing bit (-1 if equal)

// --- 5. Powers of 2 & Alignment ---
inline bool isPow2(ll x)                   { return x > 0 && (x & (x - 1)) == 0; }
inline ll   floorPow2(ll x)                { return x > 0 ? (1LL << msb(x)) : 0LL; }
inline ll   ceilPow2(ll x)                 { return x <= 1 ? 1LL : (1LL << (msb(x - 1) + 1)); }
inline ll   modPow2(ll x, int k)           { return x & lowMask(k); }           // x % (2^k)
inline ll   floorMultPow2(ll x, int k)     { return x & ~lowMask(k); }          // largest multiple of 2^k <= x
inline ll   ceilMultPow2(ll x, int k)      { return (x + lowMask(k)) & ~lowMask(k); } // smallest multiple of 2^k >= x

// --- 6. Integer Range Bitwise Queries [l..r] (0 <= l <= r) ---
inline ll   xorUpto(ll n) {                                                     // 0 ^ 1 ^ ... ^ n
    if (n < 0) return 0;
    ll r = n & 3;
    return r == 0 ? n : (r == 1 ? 1 : (r == 2 ? n + 1 : 0));
}
inline ll   xorRange(ll l, ll r)           { return l > r ? 0LL : (xorUpto(r) ^ xorUpto(l - 1)); }
inline ll   andRange(ll l, ll r) {                                              // l & (l+1) & ... & r
    if (l == r) return l;
    int k = msb(l ^ r) + 1;
    return k >= 63 ? 0LL : ((l >> k) << k);
}
inline ll   orRange(ll l, ll r) {                                               // l | (l+1) | ... | r
    return l == r ? l : (l | lowMask(msb(l ^ r) + 1));
}
inline ll   countBitUpto(ll n, int k) {                                         // # of x in [0, n] with bit k set (k <= 60)
    if (n < 0) return 0;
    ll full = (n + 1) >> (k + 1), rem = (n + 1) & lowMask(k + 1);
    return (full << k) + max(0LL, rem - (1LL << k));
}
inline ll   countBitRange(ll l, ll r, int k) { return l > r ? 0LL : countBitUpto(r, k) - countBitUpto(l - 1, k); }

// --- 7. Submasks, Gosper's Hack, Gray Code & Misc ---
inline bool isSubmask(ll sub, ll mask)     { return (sub & mask) == sub; }
inline bool isSupermask(ll sup, ll mask)   { return (sup & mask) == mask; }
inline ll   nextPopcnt(ll x) {                                                  // next > x with same popcnt (x > 0)
    ll c = x & -x, r = x + c;
    return (((r ^ x) >> 2) / c) | r;
}
inline ll   toGray(ll n)                   { return n ^ (n >> 1); }
inline ll   fromGray(ll g)                 { ll n = 0; for (; g; g >>= 1) n ^= g; return n; } // O(log g)
inline ll   reverseBits(ll x, int B)       { ll r = 0; for (int i = 0; i < B; i++) r = (r << 1) | ((x >> i) & 1LL); return r; } // O(B)
inline ll   toggleVal(ll x, ll a, ll b)    { return a ^ b ^ x; }                // flips a <-> b

// --- 8. Standard Bit Loops (copy inside solve()) ---
// Iterate set bits of x in O(popcnt(x)):
//   for (ll m = x; m; m &= m - 1) { int b = __builtin_ctzll(m); /* use b */ }
//
// Iterate non-empty submasks of mask (descending):
//   for (int sub = mask; sub > 0; sub = (sub - 1) & mask) { /* use sub */ }
//
// Iterate supermasks of mask within B bits (ascending):
//   for (int sup = mask; sup < (1 << B); sup = (sup + 1) | mask) { /* use sup */ }
//
// Iterate all B-bit masks with popcount == k (k > 0):
//   for (ll m = lowMask(k); m < (1LL << B); m = nextPopcnt(m)) { /* use m */ }
