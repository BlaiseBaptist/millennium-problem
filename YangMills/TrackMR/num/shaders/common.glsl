// Track MR. Quaternion q = a0 + i a.sigma. U(1) is the subgroup (cos, 0, 0, sin).
layout(local_size_x=64) in;
layout(constant_id=0) const uint U1 = 0;
layout(std430,binding=0) buffer B0 { vec4 U[]; };   // links of this level, U[4*site+mu]
layout(std430,binding=1) buffer B1 { vec4 H[]; };   // Q from the level below (field acting on U), same index as U
layout(std430,binding=2) buffer B2 { vec4 V[]; };   // coarse links
layout(std430,binding=3) buffer B3 { vec4 Q[]; };   // block average for each coarse link
layout(std430,binding=4) buffer B4 { float M[]; };  // 1: coarse link fixed, 0: coarse link free (its factor left out)
layout(std430,binding=5) buffer B5 { float LN[]; }; // table of log N(k), step 1/64
layout(std430,binding=6) buffer B6 { vec4 A[]; };   // accumulators
layout(std430,binding=7) buffer B7 { uvec2 P[]; };  // loop table
layout(push_constant) uniform PC { uint L, mu, off, par, sweep, seed, mode, slot; float beta, p, c, h; uint n, x0, x1, x2; } k;

vec4 mul(vec4 a, vec4 b){ return vec4(a.x*b.x-dot(a.yzw,b.yzw), a.x*b.yzw+b.x*a.yzw-cross(a.yzw,b.yzw)); }
vec4 dag(vec4 a){ return vec4(a.x,-a.yzw); }
const vec4 ONE = vec4(1,0,0,0);

uvec4 rng_c; uvec2 rng_k; vec4 rng_b; uint rng_i;
void rinit(uint idx, uint tag){ rng_c = uvec4(idx, 0u, k.sweep, tag); rng_k = uvec2(k.seed, 0x4d52u); rng_i = 4u; }
uvec4 philox(uvec4 c, uvec2 key){
  for(int i=0;i<10;i++){ uint h0,l0,h1,l1; umulExtended(0xD2511F53u,c.x,h0,l0); umulExtended(0xCD9E8D57u,c.z,h1,l1);
    c = uvec4(h1^c.y^key.x, l1, h0^c.w^key.y, l0); key += uvec2(0x9E3779B9u,0xBB67AE85u); }
  return c; }
float rnd(){ if(rng_i==4u){ uvec4 r = philox(rng_c,rng_k); rng_b = (vec4(r>>9)+0.5)/8388608.0; rng_c.y++; rng_i=0u; } return rng_b[rng_i++]; }

uint L3;
uint idx(uvec4 x){ return x.x + k.L*(x.y + k.L*(x.z + k.L*x.w)); }
uint cidx(uvec4 x){ uint C=k.L/2; return x.x + C*(x.y + C*(x.z + C*x.w)); }
uvec4 up(uvec4 x, uint d){ x[d] = x[d]+1==k.L ? 0 : x[d]+1; return x; }
uvec4 dn(uvec4 x, uint d){ x[d] = x[d]==0 ? k.L-1 : x[d]-1; return x; }
vec4 u(uvec4 x, uint d){ return U[4*idx(x)+d]; }
float lnN(float z){ float t = z*64.0; uint i = min(uint(t), 8190u); return mix(LN[i], LN[i+1], t-float(i)); }

// r with density exp(z r0) on the group
vec4 bath(float z){
  if(U1==1){
    if(z<1e-4){ float t=6.283185307*rnd(); return vec4(cos(t),0,0,sin(t)); }
    float tau=1.0+sqrt(1.0+4.0*z*z), rho=(tau-sqrt(2.0*tau))/(2.0*z), r=(1.0+rho*rho)/(2.0*rho);
    if(z<0.02) r = 1.0/z;
    for(int i=0;i<40;i++){ float q=cos(3.141592654*rnd()); float f=(1.0+r*q)/(r+q); float c=z*(r-f); float w=rnd();
      if(c*(2.0-c)-w>0.0 || log(c/w)+1.0-c>=0.0){ f=clamp(f,-1.0,1.0); float s=sqrt(1.0-f*f); return vec4(f,0,0, rnd()<0.5?s:-s); } }
    return vec4(0); }
  float a=2.0;
  if(z<1.5){ float lo=exp(-2.0*z);
    for(int i=0;i<40;i++){ float t = z<1e-4 ? 2.0*rnd()-1.0 : 1.0+log(lo+rnd()*(1.0-lo))/z; float r=rnd(); if(r*r<=1.0-t*t){a=t;break;} } }
  else for(int i=0;i<40;i++){ float c=cos(6.283185307*rnd()); float d=-(log(rnd())+c*c*log(rnd()))/z; float r=rnd(); if(r*r<=1.0-0.5*d){a=1.0-d;break;} }
  if(a>1.5) return vec4(0);
  float s=sqrt(max(0.0,1.0-a*a)), cz=2.0*rnd()-1.0, ph=6.283185307*rnd(), sr=sqrt(1.0-cz*cz);
  return vec4(a, s*sr*cos(ph), s*sr*sin(ph), s*cz); }
