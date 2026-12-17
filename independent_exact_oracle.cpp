#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <thread>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <vector>

using namespace std;

static string i128str(__int128 x){ if(x==0)return "0"; bool neg=x<0;if(neg)x=-x;string s;while(x){s.push_back('0'+x%10);x/=10;}if(neg)s.push_back('-');reverse(s.begin(),s.end());return s; }
static long double i128ld(__int128 x){ return (long double)x; }
static vector<array<int,3>> triples(int n){vector<array<int,3>>v;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)v.push_back({i,j,k});return v;}
static vector<array<int,6>> perms6(){vector<array<int,6>>ps;array<int,6>p={0,1,2,3,4,5};do ps.push_back(p);while(next_permutation(p.begin(),p.end()));return ps;}

struct Emb { uint64_t mask; array<uint16_t,1024> lut; };
struct Event { uint16_t a,b; uint8_t sigma; };
struct Setup { vector<Emb> emb; vector<Event> ev; int d[2]; };
static uint16_t permute5swap(uint16_t m,const vector<array<int,3>>&t5,int ix5[5][5][5]){
 uint16_t out=0;int p[5]={0,1,2,4,3};for(int i=0;i<10;i++)if((m>>i)&1){auto e=t5[i];array<int,3>z={p[e[0]],p[e[1]],p[e[2]]};sort(z.begin(),z.end());out|=1u<<ix5[z[0]][z[1]][z[2]];}return out;
}
static bool k4free5(uint16_t m,const vector<array<int,3>>&t5,int ix5[5][5][5]){for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)for(int c=b+1;c<5;c++)for(int d=c+1;d<5;d++){int cnt=0;array<int,4>q={a,b,c,d};for(int r=0;r<4;r++){array<int,3>e{};int z=0;for(int s=0;s<4;s++)if(s!=r)e[z++]=q[s];if((m>>ix5[e[0]][e[1]][e[2]])&1)cnt++;}if(cnt==4)return false;}return true;}
static Setup build_s3(){
 Setup S;auto t5=triples(5),t7=triples(7);int ix5[5][5][5],ix7[7][7][7];fill(&ix5[0][0][0],&ix5[0][0][0]+125,-1);fill(&ix7[0][0][0],&ix7[0][0][0]+343,-1);for(int i=0;i<10;i++){auto e=t5[i];ix5[e[0]][e[1]][e[2]]=i;}for(int i=0;i<35;i++){auto e=t7[i];ix7[e[0]][e[1]][e[2]]=i;}
 vector<uint16_t> flags[2];array<int16_t,1024> id[2];id[0].fill(-1);id[1].fill(-1);
 for(int sig=0;sig<2;sig++){vector<uint16_t>tmp;for(uint16_t m=0;m<1024;m++){if(((m>>ix5[0][1][2])&1)!=sig||!k4free5(m,t5,ix5))continue;uint16_t c=min(m,permute5swap(m,t5,ix5));tmp.push_back(c);}sort(tmp.begin(),tmp.end());tmp.erase(unique(tmp.begin(),tmp.end()),tmp.end());flags[sig]=tmp;for(int i=0;i<(int)tmp.size();i++)id[sig][tmp[i]]=i;S.d[sig]=tmp.size();}
 int embix[7][7][7][7][7];fill(&embix[0][0][0][0][0],&embix[0][0][0][0][0]+16807,-1);
 for(int r0=0;r0<7;r0++)for(int r1=0;r1<7;r1++)if(r1!=r0)for(int r2=0;r2<7;r2++)if(r2!=r0&&r2!=r1){vector<int>rem;for(int v=0;v<7;v++)if(v!=r0&&v!=r1&&v!=r2)rem.push_back(v);for(int aa=0;aa<4;aa++)for(int bb=aa+1;bb<4;bb++){int u=rem[aa],v=rem[bb];Emb E{};array<int,5>vert={r0,r1,r2,u,v};vector<pair<int,int>>pos;uint64_t mask=0;for(int li=0;li<10;li++){auto e=t5[li];array<int,3>g={vert[e[0]],vert[e[1]],vert[e[2]]};sort(g.begin(),g.end());int gi=ix7[g[0]][g[1]][g[2]];mask|=1ULL<<gi;pos.push_back({gi,li});}sort(pos.begin(),pos.end());E.mask=mask;for(int bits=0;bits<1024;bits++){uint16_t lm=0;for(int p=0;p<10;p++)if((bits>>p)&1)lm|=1u<<pos[p].second;int sig=(lm>>ix5[0][1][2])&1;uint16_t c=min(lm,permute5swap(lm,t5,ix5));int z=id[sig][c];E.lut[bits]=(z<0?65535:(uint16_t)z);}int idx=S.emb.size();S.emb.push_back(E);embix[r0][r1][r2][min(u,v)][max(u,v)]=idx;}}
 for(int r0=0;r0<7;r0++)for(int r1=0;r1<7;r1++)if(r1!=r0)for(int r2=0;r2<7;r2++)if(r2!=r0&&r2!=r1){vector<int>rem;for(int v=0;v<7;v++)if(v!=r0&&v!=r1&&v!=r2)rem.push_back(v);for(int b=1;b<4;b++){int u=rem[0],v=rem[b];vector<int>other;for(int x:rem)if(x!=u&&x!=v)other.push_back(x);int e1=embix[r0][r1][r2][min(u,v)][max(u,v)],e2=embix[r0][r1][r2][min(other[0],other[1])][max(other[0],other[1])];array<int,3>root={r0,r1,r2};sort(root.begin(),root.end());int sigbit=ix7[root[0]][root[1]][root[2]];S.ev.push_back({(uint16_t)e1,(uint16_t)e2,(uint8_t)sigbit});}}
 return S;
}
static inline uint64_t _pext_u64(uint64_t v,uint64_t m){uint64_t out=0,b=1;while(m){uint64_t z=m&-m;if(v&z)out|=b;m&=m-1;b<<=1;}return out;}
static inline int flagid(const Emb&E,uint64_t m){int z=E.lut[_pext_u64(m,E.mask)];if(z==65535){cerr<<"bad induced flag\n";exit(6);}return z;}

// Independent integer evaluator for selected five-root/six-vertex flag blocks.
// Included into the portable original ordered-root exhaustive verifier.
#include <climits>
#include <stdexcept>

struct FiveExact {
 struct Block { uint16_t sigma; uint32_t d; vector<uint32_t> flags; vector<int64_t> q; };
 struct Extension { uint64_t mask=0; array<uint16_t,1024> reorder{}; };
 struct RootSet { uint64_t mask=0; Extension a,b; };
 vector<Block> blocks;
 vector<RootSet> roots;
 array<int16_t,1024> block_at{};
 vector<array<int16_t,1024>> flag_at;
 vector<uint64_t> check_masks;
 static int64_t narrow(__int128 value) {
  if(value < LLONG_MIN || value > LLONG_MAX) throw runtime_error("five-root int64 overflow");
  return (int64_t)value;
 }
 template<class T> static T read(ifstream& f) {
  T value; f.read(reinterpret_cast<char*>(&value),sizeof(T));
  if(!f) throw runtime_error("truncated five-root candidate"); return value;
 }
 static uint32_t permute(uint32_t mask, const vector<array<int,3>>& t,
                          const vector<int>& p) {
  uint32_t out=0;
  for(size_t i=0;i<t.size();++i) if(mask&(1u<<i)) {
   auto e=t[i]; array<int,3> v={p[e[0]],p[e[1]],p[e[2]]}; sort(v.begin(),v.end());
   auto it=find(t.begin(),t.end(),v);
   if(it==t.end()) throw runtime_error("bad permutation");
   out |= 1u<<(it-t.begin());
  }
  return out;
 }
 static bool free6(uint32_t mask, const vector<array<int,3>>& t) {
  for(int a=0;a<6;++a) for(int b=a+1;b<6;++b)
   for(int c=b+1;c<6;++c) for(int d=c+1;d<6;++d) {
    array<int,4> four={a,b,c,d}; uint32_t forbidden=0;
    for(int omit=0;omit<4;++omit) {
     array<int,3> e{}; int z=0;
     for(int i=0;i<4;++i) if(i!=omit) e[z++]=four[i];
     forbidden |= 1u<<(find(t.begin(),t.end(),e)-t.begin());
    }
    if((mask&forbidden)==forbidden) return false;
   }
  return true;
 }
 explicit FiveExact(ifstream& input) {
  block_at.fill(-1); flag_at.resize(1024);
  for(auto& row:flag_at) row.fill(-1);
  uint32_t count=read<uint32_t>(input);
  if(count>23) throw runtime_error("too many five-root blocks");
  auto t5=triples(5),t6=triples(6),t7=triples(7);
  vector<pair<int,int>> pairs;
  for(int a=0;a<5;++a) for(int b=a+1;b<5;++b) pairs.push_back({a,b});
  array<uint32_t,1024> base{},extension{};
  for(int bits=0;bits<1024;++bits) {
   for(int bit=0;bit<10;++bit) if(bits&(1<<bit)) {
    base[bits] |= 1u<<(find(t6.begin(),t6.end(),t5[bit])-t6.begin());
    auto [a,b]=pairs[bit]; array<int,3> e={a,b,5};
    extension[bits] |= 1u<<(find(t6.begin(),t6.end(),e)-t6.begin());
   }
  }
  vector<vector<int>> perms; vector<int> p={0,1,2,3,4};
  do {perms.push_back(p);} while(next_permutation(p.begin(),p.end()));
  for(uint32_t bi=0;bi<count;++bi) {
   Block block; block.sigma=read<uint16_t>(input); block.d=read<uint32_t>(input);
   if(block.sigma>=1024 || block.d>1024 || !block.d) throw runtime_error("bad five-root block");
   for(const auto& previous:blocks) if(previous.sigma==block.sigma) throw runtime_error("duplicate type");
   uint32_t canonical=1024;
   for(const auto& perm:perms) canonical=min(canonical,permute(block.sigma,t5,perm));
   if(canonical!=block.sigma) throw runtime_error("noncanonical five-root type");
   block.flags.resize(block.d);
   for(auto& flag:block.flags) flag=read<uint32_t>(input);
   vector<uint32_t> independently_enumerated;
   for(int ext=0;ext<1024;++ext) {
    uint32_t flag=base[block.sigma]|extension[ext];
    if(free6(flag,t6)) independently_enumerated.push_back(flag);
   }
   sort(independently_enumerated.begin(),independently_enumerated.end());
   if(block.flags!=independently_enumerated) throw runtime_error("incomplete or misordered five-root flags");
   vector<int64_t> raw((size_t)block.d*block.d);
   for(auto& value:raw) value=read<int64_t>(input);
   for(size_t a=0;a<block.d;++a) for(size_t b=0;b<a;++b)
    if(raw[a*block.d+b]!=raw[b*block.d+a]) throw runtime_error("nonsymmetric Gram");
   block.q.assign(raw.size(),0);
   for(const auto& perm:perms) if(permute(block.sigma,t5,perm)==block.sigma) {
    vector<int> sixperm=perm; sixperm.push_back(5); vector<size_t> ids;
    for(uint32_t flag:block.flags) {
     uint32_t moved=permute(flag,t6,sixperm);
     auto it=lower_bound(block.flags.begin(),block.flags.end(),moved);
     if(it==block.flags.end() || *it!=moved) throw runtime_error("invalid flag automorphism");
     ids.push_back(it-block.flags.begin());
    }
    for(size_t a=0;a<block.d;++a) for(size_t b=0;b<block.d;++b)
     block.q[a*block.d+b]=narrow((__int128)block.q[a*block.d+b]+raw[ids[a]*block.d+ids[b]]);
   }
   for(int rooted=0;rooted<1024;++rooted) {
    for(const auto& perm:perms) if(permute(rooted,t5,perm)==block.sigma) {
     if(block_at[rooted]>=0) throw runtime_error("overlapping type classes");
     block_at[rooted]=bi; vector<int> sixperm=perm; sixperm.push_back(5);
     for(int ext=0;ext<1024;++ext) {
      uint32_t flag=permute(base[rooted]|extension[ext],t6,sixperm);
      auto it=lower_bound(block.flags.begin(),block.flags.end(),flag);
      if(it!=block.flags.end() && *it==flag) flag_at[rooted][ext]=it-block.flags.begin();
     }
     break;
    }
   }
   blocks.push_back(std::move(block));
  }
  uint32_t ncheck=read<uint32_t>(input);
  if(ncheck>100) throw runtime_error("excessive exact check masks");
  for(uint32_t i=0;i<ncheck;++i) {
   uint64_t mask=read<uint64_t>(input);
   if(mask>=(1ULL<<35)) throw runtime_error("invalid exact check mask");
   check_masks.push_back(mask);
  }
  if(input.peek()!=ifstream::traits_type::eof()) throw runtime_error("trailing candidate bytes");
  for(int u=0;u<7;++u) for(int v=u+1;v<7;++v) {
   vector<int> vertices; for(int w=0;w<7;++w) if(w!=u && w!=v) vertices.push_back(w);
   RootSet root;
   for(auto triple:t5) {
    array<int,3> e={vertices[triple[0]],vertices[triple[1]],vertices[triple[2]]};
    root.mask |= 1ULL<<(find(t7.begin(),t7.end(),e)-t7.begin());
   }
   auto build_extension=[&](int outside) {
    Extension emb; vector<pair<int,int>> reorder;
    for(int bit=0;bit<10;++bit) {
     auto [a,b]=pairs[bit]; array<int,3> e={vertices[a],vertices[b],outside};
     sort(e.begin(),e.end()); int global=find(t7.begin(),t7.end(),e)-t7.begin();
     emb.mask |= 1ULL<<global; reorder.push_back({global,bit});
    }
    sort(reorder.begin(),reorder.end());
    for(int value=0;value<1024;++value) for(int bit=0;bit<10;++bit)
     if(value&(1<<bit)) emb.reorder[value] |= 1u<<reorder[bit].second;
    return emb;
   };
   root.a=build_extension(u); root.b=build_extension(v); roots.push_back(root);
  }
 }
 __int128 value(uint64_t mask) const {
  __int128 total=0;
  if(blocks.empty()) return total;
  for(const auto& root:roots) {
   int rooted=_pext_u64(mask,root.mask),bi=block_at[rooted];
   if(bi<0) continue;
   int a=flag_at[rooted][root.a.reorder[_pext_u64(mask,root.a.mask)]];
   int b=flag_at[rooted][root.b.reorder[_pext_u64(mask,root.b.mask)]];
   if(a<0 || b<0) throw runtime_error("forbidden six-vertex flag during evaluation");
   const auto& block=blocks[bi]; total+=(__int128)2*block.q[(size_t)a*block.d+b];
  }
  return total;
 }
};

static const int16_t CUSTOM_LOOK[1024] = {0,1,1,2,1,2,2,3,1,2,2,4,5,6,6,7,1,2,5,6,2,4,6,7,2,3,6,7,6,7,8,9,1,5,2,6,2,6,4,7,2,6,3,7,6,8,7,9,2,6,6,8,3,7,7,9,4,7,7,9,7,9,9,10,11,12,12,13,14,15,15,16,12,13,13,-1,17,18,18,-1,14,15,17,18,19,20,21,22,15,16,18,-1,21,22,23,-1,14,17,15,18,19,21,20,22,15,18,16,-1,21,23,22,-1,19,21,21,23,24,25,25,26,20,22,22,-1,25,26,26,-1,11,12,14,15,12,13,15,16,14,15,19,20,17,18,21,22,12,13,17,18,13,-1,18,-1,15,16,21,22,18,-1,23,-1,14,17,19,21,15,18,20,22,19,21,24,25,21,23,25,26,15,18,21,23,16,-1,22,-1,20,22,25,26,22,-1,26,-1,27,28,29,30,29,30,31,32,29,30,33,-1,34,35,36,-1,29,30,34,35,33,-1,36,-1,31,32,36,-1,36,-1,37,-1,38,39,40,41,40,41,42,43,40,41,44,-1,45,46,47,-1,40,41,45,46,44,-1,47,-1,42,43,47,-1,47,-1,48,-1,11,14,12,15,12,15,13,16,14,19,15,20,17,21,18,22,14,19,17,21,15,20,18,22,19,24,21,25,21,25,23,26,12,17,13,18,13,18,-1,-1,15,21,16,22,18,23,-1,-1,15,21,18,23,16,22,-1,-1,20,25,22,26,22,26,-1,-1,27,29,28,30,29,31,30,32,29,33,30,-1,34,36,35,-1,38,40,39,41,40,42,41,43,40,44,41,-1,45,47,46,-1,29,34,30,35,33,36,-1,-1,31,36,32,-1,36,37,-1,-1,40,45,41,46,44,47,-1,-1,42,47,43,-1,47,48,-1,-1,27,29,29,31,28,30,30,32,38,40,40,42,39,41,41,43,29,33,34,36,30,-1,35,-1,40,44,45,47,41,-1,46,-1,29,34,33,36,30,35,-1,-1,40,45,44,47,41,46,-1,-1,31,36,36,37,32,-1,-1,-1,42,47,47,48,43,-1,-1,-1,49,50,50,51,50,51,51,52,53,54,54,-1,55,56,56,-1,53,54,55,56,54,-1,56,-1,57,58,59,-1,59,-1,60,-1,53,55,54,56,54,56,-1,-1,57,59,58,-1,59,60,-1,-1,57,59,59,60,58,-1,-1,-1,61,62,62,-1,62,-1,-1,-1,11,14,14,19,14,19,19,24,12,15,15,20,17,21,21,25,12,15,17,21,15,20,21,25,13,16,18,22,18,22,23,26,12,17,15,21,15,21,20,25,13,18,16,22,18,23,22,26,13,18,18,23,16,22,22,26,-1,-1,-1,-1,-1,-1,-1,-1,27,29,29,33,38,40,40,44,28,30,30,-1,39,41,41,-1,29,31,34,36,40,42,45,47,30,32,35,-1,41,43,46,-1,29,34,31,36,40,45,42,47,30,35,32,-1,41,46,43,-1,33,36,36,37,44,47,47,48,-1,-1,-1,-1,-1,-1,-1,-1,27,29,38,40,29,33,40,44,29,31,40,42,34,36,45,47,28,30,39,41,30,-1,41,-1,30,32,41,43,35,-1,46,-1,29,34,40,45,31,36,42,47,33,36,44,47,36,37,47,48,30,35,41,46,32,-1,43,-1,-1,-1,-1,-1,-1,-1,-1,-1,49,50,53,54,53,54,57,58,50,51,54,-1,55,56,59,-1,50,51,55,56,54,-1,59,-1,51,52,56,-1,56,-1,60,-1,53,55,57,59,57,59,61,62,54,56,58,-1,59,60,62,-1,54,56,59,60,58,-1,62,-1,-1,-1,-1,-1,-1,-1,-1,-1,27,38,29,40,29,40,33,44,29,40,31,42,34,45,36,47,29,40,34,45,31,42,36,47,33,44,36,47,36,47,37,48,28,39,30,41,30,41,-1,-1,30,41,32,43,35,46,-1,-1,30,41,35,46,32,43,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,49,53,50,54,53,57,54,58,50,54,51,-1,55,59,56,-1,53,57,55,59,57,61,59,62,54,58,56,-1,59,62,60,-1,50,55,51,56,54,59,-1,-1,51,56,52,-1,56,60,-1,-1,54,59,56,60,58,62,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,49,53,53,57,50,54,54,58,53,57,57,61,55,59,59,62,50,54,55,59,51,-1,56,-1,54,58,59,62,56,-1,60,-1,50,55,54,59,51,56,-1,-1,54,59,58,62,56,60,-1,-1,51,56,56,60,52,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1};
static const int64_t CUSTOM_W[63] = {0,-6599873501347104,-12914003875861728,-18994745972330208,-18490318809780384,-13273592191832448,-19391397895581408,-24481768121936784,-25111603362610944,-29603304442895328,-34115042048193216,9899810252020656,496544174368704,-5632739849389824,3318398047958112,-5771380393355040,-11801257053189840,-6153935480693856,-11935993228192368,-2873226237435072,-11427035331893184,-12047236253969328,-17133642642088080,-17997071785209504,-9100302634076256,-17378625486508560,-22493423120126112,24834919402986048,12663163981553472,15467079341145744,6528202452163872,6277900840652736,562249215900432,9200374396006464,5982584897994336,158297098129056,142352914513392,-5692915722198816,18054323436257856,6066868422717504,9055943804972160,128149168933584,836470972069776,-5038760977470864,3229693732870272,0,-5714141185186848,-5135545556925984,-10274079510511200,35388538357949856,23226620270798880,14239403005547232,8528760512048304,26098647392271456,17054494093023552,13892633415771120,8145208476225936,16875894984112944,11241767145145104,7992616149519408,2232305117055504,8539373583298224,2904734638200096};
static const uint8_t CUSTOM_EDGE[105] = {14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,24,23,22,21,20,19,18,17,16,15,4,3,2,1,0,30,29,28,27,26,25,18,17,16,15,8,7,6,5,0,33,32,31,27,26,25,21,20,19,15,11,10,9,5,1,34,32,31,29,28,25,23,22,19,16,13,12,9,6,2,34,33,31,30,28,26,24,22,20,17,14,12,10,7,3,34,33,32,30,29,27,24,23,21,18,14,13,11,8,4};
static const uint8_t CUSTOM_SRC[105][10] = {{0,1,2,5,6,9,15,16,19,25},{0,1,3,5,7,10,15,17,20,26},{0,1,4,5,8,11,15,18,21,27},{0,2,3,6,7,12,16,17,22,28},{0,2,4,6,8,13,16,18,23,29},{0,3,4,7,8,14,17,18,24,30},{1,2,3,9,10,12,19,20,22,31},{1,2,4,9,11,13,19,21,23,32},{1,3,4,10,11,14,20,21,24,33},{2,3,4,12,13,14,22,23,24,34},{5,6,7,9,10,12,25,26,28,31},{5,6,8,9,11,13,25,27,29,32},{5,7,8,10,11,14,26,27,30,33},{6,7,8,12,13,14,28,29,30,34},{9,10,11,12,13,14,31,32,33,34},{0,1,2,15,16,19,5,6,9,25},{0,1,3,15,17,20,5,7,10,26},{0,1,4,15,18,21,5,8,11,27},{0,2,3,16,17,22,6,7,12,28},{0,2,4,16,18,23,6,8,13,29},{0,3,4,17,18,24,7,8,14,30},{1,2,3,19,20,22,9,10,12,31},{1,2,4,19,21,23,9,11,13,32},{1,3,4,20,21,24,10,11,14,33},{2,3,4,22,23,24,12,13,14,34},{15,16,17,19,20,22,25,26,28,31},{15,16,18,19,21,23,25,27,29,32},{15,17,18,20,21,24,26,27,30,33},{16,17,18,22,23,24,28,29,30,34},{19,20,21,22,23,24,31,32,33,34},{0,5,6,15,16,25,1,2,9,19},{0,5,7,15,17,26,1,3,10,20},{0,5,8,15,18,27,1,4,11,21},{0,6,7,16,17,28,2,3,12,22},{0,6,8,16,18,29,2,4,13,23},{0,7,8,17,18,30,3,4,14,24},{5,6,7,25,26,28,9,10,12,31},{5,6,8,25,27,29,9,11,13,32},{5,7,8,26,27,30,10,11,14,33},{6,7,8,28,29,30,12,13,14,34},{15,16,17,25,26,28,19,20,22,31},{15,16,18,25,27,29,19,21,23,32},{15,17,18,26,27,30,20,21,24,33},{16,17,18,28,29,30,22,23,24,34},{25,26,27,28,29,30,31,32,33,34},{1,5,9,15,19,25,0,2,6,16},{1,5,10,15,20,26,0,3,7,17},{1,5,11,15,21,27,0,4,8,18},{1,9,10,19,20,31,2,3,12,22},{1,9,11,19,21,32,2,4,13,23},{1,10,11,20,21,33,3,4,14,24},{5,9,10,25,26,31,6,7,12,28},{5,9,11,25,27,32,6,8,13,29},{5,10,11,26,27,33,7,8,14,30},{9,10,11,31,32,33,12,13,14,34},{15,19,20,25,26,31,16,17,22,28},{15,19,21,25,27,32,16,18,23,29},{15,20,21,26,27,33,17,18,24,30},{19,20,21,31,32,33,22,23,24,34},{25,26,27,31,32,33,28,29,30,34},{2,6,9,16,19,25,0,1,5,15},{2,6,12,16,22,28,0,3,7,17},{2,6,13,16,23,29,0,4,8,18},{2,9,12,19,22,31,1,3,10,20},{2,9,13,19,23,32,1,4,11,21},{2,12,13,22,23,34,3,4,14,24},{6,9,12,25,28,31,5,7,10,26},{6,9,13,25,29,32,5,8,11,27},{6,12,13,28,29,34,7,8,14,30},{9,12,13,31,32,34,10,11,14,33},{16,19,22,25,28,31,15,17,20,26},{16,19,23,25,29,32,15,18,21,27},{16,22,23,28,29,34,17,18,24,30},{19,22,23,31,32,34,20,21,24,33},{25,28,29,31,32,34,26,27,30,33},{3,7,10,17,20,26,0,1,5,15},{3,7,12,17,22,28,0,2,6,16},{3,7,14,17,24,30,0,4,8,18},{3,10,12,20,22,31,1,2,9,19},{3,10,14,20,24,33,1,4,11,21},{3,12,14,22,24,34,2,4,13,23},{7,10,12,26,28,31,5,6,9,25},{7,10,14,26,30,33,5,8,11,27},{7,12,14,28,30,34,6,8,13,29},{10,12,14,31,33,34,9,11,13,32},{17,20,22,26,28,31,15,16,19,25},{17,20,24,26,30,33,15,18,21,27},{17,22,24,28,30,34,16,18,23,29},{20,22,24,31,33,34,19,21,23,32},{26,28,30,31,33,34,25,27,29,32},{4,8,11,18,21,27,0,1,5,15},{4,8,13,18,23,29,0,2,6,16},{4,8,14,18,24,30,0,3,7,17},{4,11,13,21,23,32,1,2,9,19},{4,11,14,21,24,33,1,3,10,20},{4,13,14,23,24,34,2,3,12,22},{8,11,13,27,29,32,5,6,9,25},{8,11,14,27,30,33,5,7,10,26},{8,13,14,29,30,34,6,7,12,28},{11,13,14,32,33,34,9,10,12,31},{18,21,23,27,29,32,15,16,19,25},{18,21,24,27,30,33,15,17,20,26},{18,23,24,29,30,34,16,17,22,28},{21,23,24,32,33,34,19,20,22,31},{27,29,30,32,33,34,25,26,28,31}};
static inline __int128 custom_eval(uint64_t m){
 __int128 val=0;
 for(int ci=0;ci<105;++ci){
  if(!((m>>CUSTOM_EDGE[ci])&1ULL)) continue;
  int z=0; const uint8_t* s=CUSTOM_SRC[ci];
  for(int j=0;j<10;++j) if((m>>s[j])&1ULL) z|=1<<j;
  int g=CUSTOM_LOOK[z];
  if(g>=0) val+=(__int128)CUSTOM_W[g];
 }
 return val;
}

struct ThreadBest{__int128 num;uint64_t mask,count;array<uint16_t,7>deck;ThreadBest():num(-((__int128)1<<120)),mask(0),count(0){}};

int main(int argc,char**argv){
 if(argc<6){cerr<<"usage: full_reps.txt support_full_ids.txt candidate.bin output.txt threads\n";return 2;}
 int nth=stoi(argv[5]);if(nth<1)return 2;
 vector<uint32_t> reps;{ifstream f(argv[1]);uint64_t x;while(f>>x)reps.push_back((uint32_t)x);}vector<int>Sids;vector<int16_t>supportIndex(reps.size(),-1);{ifstream f(argv[2]);int x;while(f>>x){supportIndex[x]=Sids.size();Sids.push_back(x);}}
 ifstream cf(argv[3],ios::binary);uint64_t D;int64_t tau;uint32_t ncls,d0,d1;cf.read((char*)&D,8);cf.read((char*)&tau,8);cf.read((char*)&ncls,4);cf.read((char*)&d0,4);cf.read((char*)&d1,4);vector<int64_t>classnum(ncls),q1(28),Q0((size_t)d0*d0),Q1((size_t)d1*d1);cf.read((char*)classnum.data(),classnum.size()*8);cf.read((char*)q1.data(),q1.size()*8);cf.read((char*)Q0.data(),Q0.size()*8);cf.read((char*)Q1.data(),Q1.size()*8);if(!cf){cerr<<"bad candidate file\n";return 3;}if(ncls!=Sids.size()){cerr<<"ncls mismatch\n";return 4;}
 Setup SS=build_s3();if((uint32_t)SS.d[0]!=d0||(uint32_t)SS.d[1]!=d1){cerr<<"dims mismatch\n";return 5;}
 FiveExact five(cf);
 auto t6=triples(6),t7=triples(7);int ix6[6][6][6],ix7[7][7][7];fill(&ix6[0][0][0],&ix6[0][0][0]+216,-1);fill(&ix7[0][0][0],&ix7[0][0][0]+343,-1);for(int i=0;i<(int)t6.size();i++){auto e=t6[i];ix6[e[0]][e[1]][e[2]]=i;}for(int i=0;i<(int)t7.size();i++){auto e=t7[i];ix7[e[0]][e[1]][e[2]]=i;}
 vector<int16_t>canon(1<<20,-1);auto ps=perms6();vector<array<int,20>>maps;for(auto&p:ps){array<int,20>mp{};for(int i=0;i<20;i++){auto e=t6[i];array<int,3>z={p[e[0]],p[e[1]],p[e[2]]};sort(z.begin(),z.end());mp[i]=ix6[z[0]][z[1]][z[2]];}maps.push_back(mp);}for(int r=0;r<(int)reps.size();r++)for(auto&mp:maps){uint32_t z=0,m=reps[r];while(m){int i=__builtin_ctz(m);z|=1u<<mp[i];m&=m-1;}canon[z]=r;} for(int z=0;z<(1<<20);z++)if(canon[z]<0){cerr<<"incomplete six-vertex representative list at mask "<<z<<"\n";return 7;}
 vector<pair<int,int>>pairs;int pairix[6][6];fill(&pairix[0][0],&pairix[0][0]+36,-1);for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){pairix[i][j]=pairix[j][i]=pairs.size();pairs.push_back({i,j});}
 vector<array<uint32_t,6>>basepart(reps.size());static uint32_t extpart[6][1<<15];for(int del=0;del<6;del++){vector<int>vs;for(int v=0;v<6;v++)if(v!=del)vs.push_back(v);vs.push_back(6);for(int am=0;am<(1<<15);am++){uint32_t z=0;for(int a=0;a<5;a++)for(int b=a+1;b<5;b++){int oa=vs[a],ob=vs[b];if((am>>pairix[oa][ob])&1)z|=1u<<ix6[a][b][5];}extpart[del][am]=z;}for(int ri:Sids){uint32_t z=0,m=reps[ri];for(int li=0;li<20;li++)if((m>>li)&1){auto e=t6[li];if(e[0]==del||e[1]==del||e[2]==del)continue;int a=find(vs.begin(),vs.end(),e[0])-vs.begin(),b=find(vs.begin(),vs.end(),e[1])-vs.begin(),c=find(vs.begin(),vs.end(),e[2])-vs.begin();array<int,3>q={a,b,c};sort(q.begin(),q.end());z|=1u<<ix6[q[0]][q[1]][q[2]];}basepart[ri][del]=z;}}
 int ut[7][7],pos=0;for(int i=0;i<7;i++)for(int j=i;j<7;j++)ut[i][j]=ut[j][i]=pos++;
 struct PI{uint64_t fu,ru,fv,rv;};vector<PI>pis;for(int root=0;root<7;root++){vector<int>rem;for(int v=0;v<7;v++)if(v!=root)rem.push_back(v);for(int b=1;b<6;b++)for(int c=b+1;c<6;c++){array<int,3>U={rem[0],rem[b],rem[c]};bool in[7]={};for(int x:U)in[x]=1;array<int,3>V{};int vi=0;for(int x:rem)if(!in[x])V[vi++]=x;auto mf=[&](array<int,3>W){sort(W.begin(),W.end());uint64_t fm=1ULL<<ix7[W[0]][W[1]][W[2]],rm=0;for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){array<int,3>e={root,W[i],W[j]};sort(e.begin(),e.end());rm|=1ULL<<ix7[e[0]][e[1]][e[2]];}return pair<uint64_t,uint64_t>{fm,rm};};auto u=mf(U),v=mf(V);pis.push_back({u.first,u.second,v.first,v.second});}}
 auto cat=[&](uint64_t m,uint64_t fm,uint64_t rm){int f=(m&fm)?1:0,k=__builtin_popcountll(m&rm);return f?4+k:k;};
 vector<ThreadBest> best(nth);
vector<thread> workers;for(int worker=0;worker<nth;worker++)workers.emplace_back([&,worker]{for(long long si=worker;si<(long long)Sids.size();si+=nth){int tid=worker,ri=Sids[si];uint32_t H=reps[ri];vector<uint16_t>forb;for(int i=0;i<20;i++)if((H>>i)&1){auto e=t6[i];forb.push_back((1u<<pairix[e[0]][e[1]])|(1u<<pairix[e[0]][e[2]])|(1u<<pairix[e[1]][e[2]]));}vector<char>allow(1<<15,1);for(uint16_t f:forb){uint16_t rest=((1u<<15)-1)^f;for(uint16_t sub=rest;;sub=(sub-1)&rest){allow[f|sub]=0;if(!sub)break;}}
  uint64_t base7=0;for(int i=0;i<20;i++)if((H>>i)&1){auto e=t6[i];base7|=1ULL<<ix7[e[0]][e[1]][e[2]];}
  for(int am=0;am<(1<<15);am++)if(allow[am]){
   array<uint16_t,7>deck{};bool ok=true;__int128 num=0;for(int del=0;del<6;del++){int fid=canon[basepart[ri][del]|extpart[del][am]],sid=(fid>=0?supportIndex[fid]:-1);if(sid<0){ok=false;break;}deck[del]=sid;num+=classnum[sid];}if(!ok)continue;int sri=supportIndex[ri];deck[6]=sri;num+=classnum[sri];
   uint64_t m7=base7;for(int pi=0;pi<15;pi++)if((am>>pi)&1){auto [a,b]=pairs[pi];m7|=1ULL<<ix7[a][b][6];}
   array<uint16_t,28>feat{};for(auto&z:pis){int aa=cat(m7,z.fu,z.ru),bb=cat(m7,z.fv,z.rv);feat[ut[aa][bb]]+=2;}for(int k=0;k<28;k++)num+=(__int128)36*feat[k]*q1[k];
   for(auto&e:SS.ev){int sig=(m7>>e.sigma)&1,i=flagid(SS.emb[e.a],m7),j=flagid(SS.emb[e.b],m7);num+=(__int128)8*(sig?Q1[(size_t)i*d1+j]:Q0[(size_t)i*d0+j]);}
   num += five.value(m7);
   num += custom_eval(m7);
   best[tid].count++;if(num>best[tid].num){best[tid].num=num;best[tid].mask=m7;best[tid].deck=deck;}
  }
 }
 });for(auto&worker:workers)worker.join();
 ThreadBest ans;uint64_t total=0;for(auto&b:best){total+=b.count;if(b.num>ans.num)ans=b;}__int128 den=(__int128)5040*D*D;
 ofstream o(argv[4]);o<<"raw_count "<<total<<"\nmax_numerator "<<i128str(ans.num)<<"\ndenominator "<<i128str(den)<<"\nmax_mask "<<ans.mask<<"\ndecimal "<<(double)(i128ld(ans.num)/i128ld(den))<<"\n";o<<"deck";for(auto z:ans.deck)o<<" "<<z;o<<"\n";
 o<<"custom_at_max "<<i128str(custom_eval(ans.mask))<<"\n";
 o<<"five_at_max "<<i128str(five.value(ans.mask))<<"\n";
 for(size_t i=0;i<five.check_masks.size();++i) o<<"five_check_"<<i<<" "<<i128str(five.value(five.check_masks[i]))<<"\n";
 cerr<<"raw "<<total<<" max "<<i128str(ans.num)<<" / "<<i128str(den)<<" = "<<(double)(i128ld(ans.num)/i128ld(den))<<" mask "<<ans.mask<<"\n";
}
