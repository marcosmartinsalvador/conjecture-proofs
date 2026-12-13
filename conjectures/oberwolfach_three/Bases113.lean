import conjectures.oberwolfach_three.Cover
import conjectures.oberwolfach_three.Seeds0
import conjectures.oberwolfach_three.Seeds1
import conjectures.oberwolfach_three.Seeds2
import conjectures.oberwolfach_three.Seeds3

namespace Ober
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem base113_3 : Row 113 3 3 := by
  refine rowCons (realize seed2208 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2209 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2210 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2211 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2212 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2213 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2214 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2215 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2216 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2217 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2218 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2219 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2220 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2221 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2222 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2223 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2224 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2225 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2226 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2227 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2220 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2221 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2222 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2223 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2224 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2225 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2226 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2227 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2220 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2221 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2222 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2223 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2224 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2225 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2226 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2227 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2220 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2221 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2222 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2223 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2224 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2225 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2226 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2227 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2220 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2228 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2229 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2223 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2224 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2225 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2226 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2227 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2220 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_4 : Row 113 4 4 := by
  refine rowCons (realize seed2230 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2231 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2232 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2233 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2234 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2235 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2236 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2237 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2238 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2239 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2240 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2241 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2242 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2243 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2244 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2245 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2246 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2247 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2248 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2241 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2249 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2243 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2250 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2245 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2246 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2247 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2248 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2241 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2249 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2243 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2250 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2245 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2246 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2247 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2248 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2241 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2249 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2243 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2250 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2245 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2246 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2247 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2248 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2241 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2249 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2243 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2250 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2245 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2246 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2247 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2248 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_5 : Row 113 5 5 := by
  refine rowCons (realize seed2251 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2252 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2253 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2254 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2255 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2256 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2257 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2258 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2259 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2260 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2261 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2262 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2263 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2264 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2265 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2266 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2267 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2260 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2261 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2262 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2268 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2264 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2265 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2266 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2267 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2260 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2261 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2262 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2268 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2264 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2265 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2266 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2267 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2260 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2261 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2262 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2268 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2264 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2265 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2266 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2267 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2269 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2261 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2270 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2268 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2264 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2271 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2266 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2267 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2269 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_6 : Row 113 6 6 := by
  refine rowCons (realize seed2272 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2273 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2274 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2275 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2276 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2277 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2278 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2279 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2280 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2281 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2282 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2283 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2284 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2285 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2286 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2279 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2287 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2281 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2288 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2283 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2284 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2285 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2286 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2279 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2287 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2281 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2288 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2283 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2284 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2285 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2286 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2279 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2287 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2281 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2288 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2283 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2284 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2285 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2286 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2289 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2287 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2281 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2288 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2283 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2284 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2285 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2286 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2289 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_7 : Row 113 7 7 := by
  refine rowCons (realize seed2290 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2291 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2292 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2293 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2294 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2295 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2296 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2297 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2298 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2299 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2300 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2301 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2302 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2303 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2304 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2297 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2305 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2299 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2300 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2301 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2302 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2303 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2304 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2297 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2305 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2299 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2300 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2301 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2302 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2303 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2304 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2297 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2305 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2299 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2300 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2301 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2302 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2303 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2304 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2306 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2305 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2299 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2300 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2301 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2302 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2303 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2304 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_8 : Row 113 8 8 := by
  refine rowCons (realize seed2307 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2308 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2309 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2310 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2311 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2312 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2313 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2314 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2315 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2316 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2317 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2318 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2319 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2312 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2320 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2314 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2315 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2316 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2317 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2318 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2319 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2312 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2320 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2314 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2315 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2316 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2317 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2318 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2319 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2312 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2320 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2314 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2315 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2316 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2317 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2318 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2319 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2321 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2320 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2314 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2315 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2322 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2323 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2324 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2325 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_9 : Row 113 9 9 := by
  refine rowCons (realize seed2326 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2327 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2328 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2329 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2330 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2331 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2332 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2333 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2334 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2335 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2336 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2337 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2338 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2331 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2332 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2333 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2339 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2335 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2336 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2337 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2338 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2331 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2332 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2333 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2339 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2335 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2336 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2337 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2338 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2331 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2332 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2333 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2339 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2335 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2336 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2337 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2338 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2340 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2332 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2341 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2339 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2342 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2343 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2337 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_10 : Row 113 10 10 := by
  refine rowCons (realize seed2344 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2345 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2346 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2347 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2348 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2349 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2350 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2351 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2352 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2353 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2354 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2347 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2348 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2349 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2350 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2351 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2352 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2353 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2354 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2347 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2348 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2349 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2350 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2351 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2352 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2353 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2354 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2347 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2348 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2349 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2350 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2351 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2352 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2353 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2354 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2355 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2356 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2349 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2357 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2358 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2359 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2360 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_11 : Row 113 11 11 := by
  refine rowCons (realize seed2361 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2362 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2363 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2364 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2365 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2221 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2222 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2366 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2367 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2368 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2369 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2364 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2365 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2221 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2222 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2366 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2367 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2368 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2369 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2364 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2365 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2221 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2222 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2366 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2367 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2368 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2369 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2364 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2365 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2221 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2222 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2366 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2367 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2368 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2369 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2370 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2371 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2372 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2373 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2374 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2375 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_12 : Row 113 12 12 := by
  refine rowCons (realize seed2376 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2377 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2378 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2379 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2380 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2381 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2382 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2383 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2384 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2385 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2386 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2379 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2380 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2381 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2382 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2383 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2384 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2385 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2386 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2379 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2380 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2381 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2382 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2383 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2384 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2385 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2386 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2379 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2380 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2381 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2382 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2383 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2384 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2385 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2386 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2387 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2388 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2389 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2390 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_13 : Row 113 13 13 := by
  refine rowCons (realize seed2391 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2260 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2392 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2262 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2393 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2394 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2265 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2395 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2396 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2260 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2392 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2262 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2268 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2394 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2265 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2395 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2396 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2260 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2392 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2262 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2268 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2394 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2265 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2395 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2396 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2260 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2392 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2262 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2268 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2394 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2265 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2395 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2396 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2397 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2398 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2399 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2268 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2400 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_14 : Row 113 14 14 := by
  refine rowCons (realize seed2401 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2402 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2403 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2404 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2405 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2406 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2407 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2279 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2408 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2402 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2403 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2409 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2405 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2406 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2410 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2279 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2408 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2411 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2412 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2409 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2405 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2413 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2410 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2279 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2408 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2411 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2412 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2409 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2405 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2413 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2410 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2414 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2408 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2411 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2412 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2409 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_15 : Row 113 15 15 := by
  refine rowCons (realize seed2415 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2416 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2417 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2418 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2419 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2420 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2421 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2297 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2422 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2423 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2424 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2418 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2425 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2420 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2421 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2297 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2422 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2423 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2424 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2418 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2425 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2420 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2421 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2297 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2422 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2423 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2424 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2418 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2425 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2420 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2426 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2427 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2422 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2423 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2424 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_16 : Row 113 16 16 := by
  refine rowCons (realize seed2428 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2316 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2317 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2318 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2319 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2312 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2429 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2430 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2431 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2316 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2317 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2318 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2319 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2312 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2429 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2430 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2431 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2316 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2317 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2318 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2319 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2312 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2429 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2430 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2431 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2316 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2317 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2318 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2319 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2321 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2429 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2430 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2431 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_17 : Row 113 17 17 := by
  refine rowCons (realize seed2432 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2335 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2336 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2433 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2434 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2331 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2435 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2333 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2339 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2335 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2336 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2433 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2434 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2331 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2435 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2333 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2339 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2335 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2336 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2433 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2436 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2331 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2435 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2333 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2339 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2335 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2336 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2437 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2436 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2438 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2435 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2439 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_18 : Row 113 18 18 := by
  refine rowCons (realize seed2352 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2353 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2354 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2347 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2348 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2440 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2350 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2351 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2352 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2353 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2354 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2347 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2348 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2440 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2350 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2351 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2352 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2353 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2354 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2347 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2348 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2440 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2350 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2351 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2352 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2353 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2354 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2355 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2441 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2440 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_19 : Row 113 19 19 := by
  refine rowCons (realize seed2367 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2442 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2443 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2364 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2365 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2221 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2222 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2366 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2367 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2444 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2445 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2364 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2365 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2221 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2222 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2366 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2367 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2444 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2445 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2364 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2365 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2221 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2222 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2366 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2367 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2444 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2445 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2370 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2371 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_20 : Row 113 20 20 := by
  refine rowCons (realize seed2384 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2385 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2446 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2379 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2380 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2381 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2382 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2383 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2384 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2385 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2446 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2379 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2380 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2381 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2382 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2383 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2384 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2385 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2446 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2379 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2380 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2381 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2382 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2383 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2384 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2385 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2446 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_21 : Row 113 21 21 := by
  refine rowCons (realize seed2396 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2260 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2392 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2262 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2268 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2394 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2265 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2395 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2396 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2260 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2392 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2262 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2268 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2394 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2265 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2395 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2396 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2260 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2392 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2262 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2268 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2394 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2265 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2395 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2396 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2397 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_22 : Row 113 22 22 := by
  refine rowCons (realize seed2408 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2402 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2403 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2409 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2405 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2406 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2410 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2279 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2408 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2411 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2412 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2409 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2405 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2413 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2410 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2279 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2408 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2411 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2412 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2409 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2405 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2413 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2410 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2414 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_23 : Row 113 23 23 := by
  refine rowCons (realize seed2422 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2423 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2424 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2418 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2425 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2420 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2421 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2297 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2422 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2423 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2424 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2418 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2425 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2420 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2421 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2297 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2422 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2423 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2424 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2418 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2425 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2420 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2426 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_24 : Row 113 24 24 := by
  refine rowCons (realize seed2431 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2316 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2317 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2318 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2319 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2312 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2429 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2430 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2431 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2316 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2317 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2318 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2319 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2312 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2429 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2430 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2431 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2316 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2317 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2318 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2319 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_25 : Row 113 25 25 := by
  refine rowCons (realize seed2339 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2335 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2336 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2433 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2434 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2331 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2435 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2333 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2339 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2335 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2336 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2433 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2436 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2331 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2435 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2333 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2339 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2335 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2336 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2437 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_26 : Row 113 26 26 := by
  refine rowCons (realize seed2352 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2353 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2354 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2347 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2348 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2440 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2350 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2351 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2352 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2353 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2354 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2347 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2348 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2440 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2350 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2351 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2352 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2353 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_27 : Row 113 27 27 := by
  refine rowCons (realize seed2367 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2444 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2445 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2364 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2365 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2221 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2222 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2366 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2367 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2444 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2445 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2364 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2365 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2221 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2222 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2366 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2367 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_28 : Row 113 28 28 := by
  refine rowCons (realize seed2384 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2385 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2446 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2379 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2380 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2381 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2382 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2383 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2384 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2385 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2446 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2379 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2380 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2381 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2382 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_29 : Row 113 29 29 := by
  refine rowCons (realize seed2396 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2260 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2392 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2262 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2268 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2394 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2265 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2395 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2396 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2260 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2392 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2262 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2268 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2394 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_30 : Row 113 30 30 := by
  refine rowCons (realize seed2408 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2411 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2412 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2409 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2405 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2413 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2410 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2279 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2408 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2411 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2412 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2409 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_31 : Row 113 31 31 := by
  refine rowCons (realize seed2422 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2423 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2424 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2418 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2425 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2420 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2421 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2297 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2422 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2423 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2424 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_32 : Row 113 32 32 := by
  refine rowCons (realize seed2431 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2316 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2317 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2318 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2319 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2312 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2429 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2430 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2431 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_33 : Row 113 33 33 := by
  refine rowCons (realize seed2339 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2335 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2336 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2433 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2436 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2331 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2435 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2333 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_34 : Row 113 34 34 := by
  refine rowCons (realize seed2352 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2353 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2354 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2347 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2348 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2440 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_35 : Row 113 35 35 := by
  refine rowCons (realize seed2367 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2444 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2445 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2364 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2365 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_36 : Row 113 36 36 := by
  refine rowCons (realize seed2447 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2385 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2446 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base113_37 : Row 113 37 37 := by
  refine rowCons (realize seed2448 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2397 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri113 : Tri 113 3 := by
  refine triCons base113_3 ?_
  refine triCons base113_4 ?_
  refine triCons base113_5 ?_
  refine triCons base113_6 ?_
  refine triCons base113_7 ?_
  refine triCons base113_8 ?_
  refine triCons base113_9 ?_
  refine triCons base113_10 ?_
  refine triCons base113_11 ?_
  refine triCons base113_12 ?_
  refine triCons base113_13 ?_
  refine triCons base113_14 ?_
  refine triCons base113_15 ?_
  refine triCons base113_16 ?_
  refine triCons base113_17 ?_
  refine triCons base113_18 ?_
  refine triCons base113_19 ?_
  refine triCons base113_20 ?_
  refine triCons base113_21 ?_
  refine triCons base113_22 ?_
  refine triCons base113_23 ?_
  refine triCons base113_24 ?_
  refine triCons base113_25 ?_
  refine triCons base113_26 ?_
  refine triCons base113_27 ?_
  refine triCons base113_28 ?_
  refine triCons base113_29 ?_
  refine triCons base113_30 ?_
  refine triCons base113_31 ?_
  refine triCons base113_32 ?_
  refine triCons base113_33 ?_
  refine triCons base113_34 ?_
  refine triCons base113_35 ?_
  refine triCons base113_36 ?_
  refine triCons base113_37 ?_
  exact endTri (by decide)

theorem base114_3 : Row 114 3 3 := by
  refine rowCons (realize seed2449 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2451 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2452 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2453 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2454 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2455 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2456 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2449 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2452 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2453 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2454 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2455 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2456 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2449 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2452 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2453 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2454 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2455 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2456 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2449 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2452 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2453 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2454 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2455 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2456 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2449 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2452 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2453 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2454 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2455 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2456 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2458 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2459 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2460 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2461 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2454 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2455 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2462 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2463 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2459 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2464 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2465 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2461 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_4 : Row 114 4 4 := by
  refine rowCons (realize seed2466 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2467 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2468 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2469 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2470 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2471 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2472 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2473 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2474 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2475 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2468 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2469 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2470 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2471 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2472 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2473 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2474 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2475 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2468 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2469 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2470 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2471 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2472 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2473 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2474 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2475 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2468 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2469 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2470 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2471 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2472 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2473 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2474 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2475 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2468 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2476 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2470 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2471 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2472 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2477 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2474 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2475 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2478 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2476 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2470 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2471 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2479 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2477 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2474 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2480 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2478 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2476 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_5 : Row 114 5 5 := by
  refine rowCons (realize seed2481 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2482 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2483 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2484 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2485 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2486 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2487 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2488 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2489 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2482 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2483 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2484 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2485 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2486 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2487 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2488 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2489 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2482 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2483 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2484 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2485 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2486 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2487 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2488 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2489 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2482 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2483 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2484 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2485 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2486 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2487 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2488 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2489 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2490 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2483 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2484 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2485 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2486 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2491 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2492 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2489 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2490 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2493 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2484 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2485 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2486 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2491 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2492 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2494 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2495 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_6 : Row 114 6 6 := by
  refine rowCons (realize seed2496 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2497 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2498 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2499 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2500 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2501 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2502 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2503 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2496 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2497 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2498 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2499 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2500 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2501 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2502 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2503 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2496 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2497 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2498 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2499 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2500 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2501 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2502 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2503 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2496 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2497 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2498 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2499 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2500 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2501 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2502 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2503 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2496 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2504 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2498 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2499 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2505 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2501 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2502 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2503 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2506 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2507 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2498 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2499 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2505 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2508 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2502 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2509 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2506 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_7 : Row 114 7 7 := by
  refine rowCons (realize seed2510 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2511 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2512 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2513 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2514 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2515 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2516 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2517 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2510 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2511 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2512 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2513 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2514 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2515 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2516 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2517 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2510 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2511 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2512 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2513 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2514 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2515 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2516 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2517 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2510 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2511 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2512 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2513 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2514 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2515 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2516 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2517 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2518 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2511 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2512 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2519 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2520 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2521 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2516 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2517 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2518 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2511 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2512 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2519 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2522 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2521 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2523 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_8 : Row 114 8 8 := by
  refine rowCons (realize seed2524 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2525 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2526 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2527 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2528 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2529 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2530 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2531 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2524 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2526 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2527 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2528 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2529 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2530 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2531 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2524 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2526 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2527 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2528 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2529 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2530 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2531 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2524 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2526 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2527 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2528 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2529 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2533 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2531 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2524 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2526 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2534 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2528 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2529 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2533 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2531 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2524 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2535 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2534 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2536 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2537 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_9 : Row 114 9 9 := by
  refine rowCons (realize seed2538 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2539 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2540 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2541 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2542 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2543 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2544 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2545 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2546 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2539 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2540 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2541 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2542 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2543 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2544 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2545 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2546 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2539 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2540 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2541 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2542 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2543 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2544 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2545 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2546 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2539 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2540 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2547 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2542 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2543 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2544 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2545 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2546 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2548 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2549 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2547 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2542 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2543 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2544 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2545 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2546 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2548 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2549 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2547 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_10 : Row 114 10 10 := by
  refine rowCons (realize seed2550 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2551 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2552 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2553 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2554 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2555 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2556 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2557 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2550 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2551 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2552 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2553 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2554 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2555 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2556 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2557 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2550 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2551 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2552 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2553 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2554 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2555 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2556 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2557 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2550 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2551 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2552 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2553 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2554 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2555 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2556 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2557 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2550 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2558 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2559 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2553 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2554 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2555 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2556 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2560 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2561 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2562 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2559 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_11 : Row 114 11 11 := by
  refine rowCons (realize seed2449 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2563 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2564 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2565 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2566 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2456 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2449 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2563 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2564 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2565 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2566 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2456 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2449 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2563 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2564 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2565 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2566 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2456 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2449 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2563 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2564 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2565 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2566 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2456 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2458 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2459 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2563 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2564 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2567 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2568 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2569 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2570 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_12 : Row 114 12 12 := by
  refine rowCons (realize seed2571 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2572 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2573 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2469 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2574 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2575 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2576 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2473 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2571 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2572 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2573 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2469 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2574 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2575 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2576 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2473 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2571 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2572 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2573 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2469 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2574 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2575 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2576 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2473 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2571 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2572 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2573 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2577 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2574 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2578 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2576 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2579 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2580 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2581 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2573 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2582 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2583 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2578 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2576 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2584 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_13 : Row 114 13 13 := by
  refine rowCons (realize seed2489 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2482 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2585 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2586 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2587 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2588 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2491 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2488 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2489 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2482 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2585 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2586 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2587 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2588 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2491 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2488 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2489 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2482 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2585 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2586 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2587 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2588 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2491 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2488 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2489 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2589 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2585 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2586 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2587 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2588 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2491 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2590 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2489 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2589 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2591 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2592 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2587 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2593 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_14 : Row 114 14 14 := by
  refine rowCons (realize seed2594 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2497 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2595 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2596 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2500 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2597 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2598 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2503 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2594 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2497 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2595 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2596 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2500 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2597 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2598 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2503 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2594 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2497 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2595 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2596 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2500 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2508 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2598 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2503 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2594 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2504 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2595 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2596 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2599 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2508 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2598 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2503 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2600 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2601 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2602 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2596 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2599 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_15 : Row 114 15 15 := by
  refine rowCons (realize seed2510 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2603 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2604 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2513 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2514 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2515 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2516 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2605 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2510 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2603 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2604 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2513 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2514 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2515 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2516 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2605 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2510 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2603 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2604 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2513 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2514 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2515 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2516 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2606 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2607 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2603 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2604 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2519 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2520 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2608 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2516 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2606 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2609 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2603 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2610 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_16 : Row 114 16 16 := by
  refine rowCons (realize seed2611 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2526 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2527 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2528 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2529 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2530 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2612 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2611 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2526 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2527 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2528 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2529 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2530 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2612 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2611 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2526 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2527 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2528 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2529 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2533 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2612 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2613 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2526 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2534 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2528 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2529 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2533 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2612 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2613 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_17 : Row 114 17 17 := by
  refine rowCons (realize seed2546 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2539 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2540 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2541 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2542 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2543 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2544 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2545 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2546 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2539 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2540 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2541 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2542 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2543 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2544 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2545 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2546 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2539 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2540 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2614 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2542 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2543 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2544 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2545 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2546 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2548 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2615 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2614 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2542 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2543 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2544 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2545 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_18 : Row 114 18 18 := by
  refine rowCons (realize seed2550 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2551 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2552 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2553 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2554 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2555 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2556 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2557 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2550 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2551 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2552 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2553 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2554 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2555 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2556 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2557 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2550 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2551 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2552 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2553 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2554 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2555 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2556 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2557 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2550 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2558 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2616 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2553 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2554 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2555 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2556 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_19 : Row 114 19 19 := by
  refine rowCons (realize seed2449 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2563 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2564 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2565 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2566 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2456 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2449 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2563 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2564 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2565 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2566 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2456 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2449 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2563 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2564 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2565 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2566 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2456 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2458 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2459 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2563 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2564 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_20 : Row 114 20 20 := by
  refine rowCons (realize seed2571 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2572 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2573 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2469 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2574 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2575 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2576 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2473 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2571 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2572 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2573 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2469 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2574 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2575 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2576 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2473 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2571 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2572 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2573 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2577 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2574 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2617 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2576 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2579 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2580 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2618 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2573 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2582 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_21 : Row 114 21 21 := by
  refine rowCons (realize seed2489 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2482 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2585 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2586 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2587 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2588 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2491 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2488 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2489 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2482 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2585 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2586 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2587 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2588 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2491 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2488 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2489 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2589 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2585 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2586 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2587 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2588 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2491 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2590 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2489 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2589 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_22 : Row 114 22 22 := by
  refine rowCons (realize seed2594 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2497 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2595 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2596 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2500 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2597 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2598 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2503 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2594 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2497 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2595 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2596 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2500 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2508 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2598 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2503 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2594 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2504 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2595 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2596 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2599 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2508 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2598 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2503 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2600 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_23 : Row 114 23 23 := by
  refine rowCons (realize seed2510 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2603 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2604 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2513 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2514 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2515 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2516 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2605 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2510 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2603 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2604 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2513 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2514 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2515 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2516 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2606 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2607 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2603 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2604 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2519 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2520 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2608 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2516 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_24 : Row 114 24 24 := by
  refine rowCons (realize seed2611 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2526 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2527 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2528 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2529 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2530 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2612 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2611 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2526 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2527 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2528 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2529 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2533 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2612 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2613 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2526 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2534 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2528 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2529 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_25 : Row 114 25 25 := by
  refine rowCons (realize seed2546 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2539 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2540 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2541 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2542 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2543 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2544 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2545 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2546 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2539 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2540 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2614 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2542 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2543 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2544 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2545 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2546 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2548 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2615 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2614 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_26 : Row 114 26 26 := by
  refine rowCons (realize seed2550 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2551 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2552 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2553 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2554 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2555 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2556 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2557 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2550 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2551 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2552 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2553 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2554 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2555 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2556 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2557 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2550 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2558 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2616 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_27 : Row 114 27 27 := by
  refine rowCons (realize seed2449 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2563 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2564 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2565 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2566 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2456 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2449 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2563 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2564 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2565 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2566 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2456 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2458 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_28 : Row 114 28 28 := by
  refine rowCons (realize seed2571 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2572 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2573 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2469 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2574 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2575 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2576 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2473 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2571 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2572 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2573 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2577 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2574 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2617 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2576 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2579 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_29 : Row 114 29 29 := by
  refine rowCons (realize seed2489 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2482 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2585 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2586 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2587 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2588 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2491 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2488 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2489 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2589 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2585 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2586 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2587 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2588 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_30 : Row 114 30 30 := by
  refine rowCons (realize seed2594 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2497 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2595 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2596 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2500 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2508 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2598 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2503 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2594 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2504 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2595 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2596 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2599 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_31 : Row 114 31 31 := by
  refine rowCons (realize seed2510 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2603 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2604 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2513 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2514 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2515 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2516 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2606 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2607 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2603 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2604 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_32 : Row 114 32 32 := by
  refine rowCons (realize seed2611 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2526 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2527 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2528 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2529 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2533 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2612 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2613 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2532 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_33 : Row 114 33 33 := by
  refine rowCons (realize seed2546 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2539 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2540 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2614 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2542 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2543 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2544 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2545 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_34 : Row 114 34 34 := by
  refine rowCons (realize seed2550 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2551 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2552 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2553 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2554 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2555 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2556 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_35 : Row 114 35 35 := by
  refine rowCons (realize seed2449 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2450 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2457 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2563 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2564 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_36 : Row 114 36 36 := by
  refine rowCons (realize seed2571 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2572 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2573 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2582 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_37 : Row 114 37 37 := by
  refine rowCons (realize seed2489 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2589 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base114_38 : Row 114 38 38 := by
  refine rowCons (realize seed2619 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri114 : Tri 114 3 := by
  refine triCons base114_3 ?_
  refine triCons base114_4 ?_
  refine triCons base114_5 ?_
  refine triCons base114_6 ?_
  refine triCons base114_7 ?_
  refine triCons base114_8 ?_
  refine triCons base114_9 ?_
  refine triCons base114_10 ?_
  refine triCons base114_11 ?_
  refine triCons base114_12 ?_
  refine triCons base114_13 ?_
  refine triCons base114_14 ?_
  refine triCons base114_15 ?_
  refine triCons base114_16 ?_
  refine triCons base114_17 ?_
  refine triCons base114_18 ?_
  refine triCons base114_19 ?_
  refine triCons base114_20 ?_
  refine triCons base114_21 ?_
  refine triCons base114_22 ?_
  refine triCons base114_23 ?_
  refine triCons base114_24 ?_
  refine triCons base114_25 ?_
  refine triCons base114_26 ?_
  refine triCons base114_27 ?_
  refine triCons base114_28 ?_
  refine triCons base114_29 ?_
  refine triCons base114_30 ?_
  refine triCons base114_31 ?_
  refine triCons base114_32 ?_
  refine triCons base114_33 ?_
  refine triCons base114_34 ?_
  refine triCons base114_35 ?_
  refine triCons base114_36 ?_
  refine triCons base114_37 ?_
  refine triCons base114_38 ?_
  exact endTri (by decide)

theorem base115_3 : Row 115 3 3 := by
  refine rowCons (realize seed2620 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2621 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2623 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2624 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2625 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2626 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2627 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2628 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2629 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2623 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2625 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2626 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2627 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2628 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2629 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2623 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2625 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2626 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2627 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2628 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2629 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2623 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2625 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2626 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2627 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2628 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2629 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2623 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2625 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2626 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2627 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2628 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2629 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2631 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2623 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2625 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2626 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2627 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2628 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2629 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2631 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2623 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2632 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2625 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_4 : Row 115 4 4 := by
  refine rowCons (realize seed2633 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2635 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2636 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2637 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2638 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2639 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2640 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2641 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2643 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2637 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2638 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2639 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2640 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2641 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2643 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2637 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2638 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2639 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2640 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2641 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2643 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2637 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2638 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2639 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2640 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2641 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2643 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2637 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2638 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2639 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2640 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2644 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2645 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2643 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2637 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2638 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2639 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2640 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2644 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2646 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2647 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2643 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_5 : Row 115 5 5 := by
  refine rowCons (realize seed2648 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2649 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2650 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2651 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2652 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2653 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2654 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2655 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2656 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2650 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2651 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2652 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2653 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2654 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2655 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2656 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2650 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2651 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2652 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2653 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2654 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2655 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2656 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2650 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2651 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2652 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2653 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2654 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2655 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2656 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2658 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2651 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2652 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2653 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2659 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2660 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2656 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2658 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2651 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2652 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2653 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2659 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2660 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2661 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2662 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2663 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_6 : Row 115 6 6 := by
  refine rowCons (realize seed2664 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2665 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2666 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2667 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2668 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2669 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2670 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2671 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2664 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2665 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2666 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2667 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2668 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2669 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2670 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2671 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2664 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2665 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2666 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2667 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2668 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2669 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2670 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2671 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2664 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2665 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2666 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2667 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2668 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2669 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2670 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2671 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2672 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2673 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2666 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2667 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2668 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2674 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2675 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2671 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2672 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2673 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2666 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2667 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2668 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2674 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2675 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2676 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2677 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_7 : Row 115 7 7 := by
  refine rowCons (realize seed2678 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2679 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2680 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2681 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2682 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2683 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2684 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2685 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2678 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2679 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2680 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2681 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2682 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2683 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2684 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2685 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2678 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2679 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2680 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2681 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2682 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2683 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2684 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2685 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2678 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2679 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2680 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2681 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2682 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2683 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2684 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2685 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2686 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2679 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2687 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2681 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2682 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2688 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2684 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2685 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2686 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2679 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2687 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2681 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2682 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2688 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2689 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2685 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_8 : Row 115 8 8 := by
  refine rowCons (realize seed2690 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2691 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2692 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2693 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2694 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2695 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2696 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2697 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2690 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2691 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2692 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2693 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2694 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2695 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2696 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2697 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2690 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2691 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2692 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2693 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2694 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2695 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2696 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2697 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2690 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2691 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2692 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2693 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2698 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2695 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2696 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2697 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2699 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2700 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2692 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2693 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2698 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2701 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2696 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2697 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2699 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2700 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2692 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2693 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2698 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2702 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_9 : Row 115 9 9 := by
  refine rowCons (realize seed2703 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2704 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2705 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2706 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2707 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2708 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2709 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2710 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2703 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2704 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2705 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2706 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2707 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2708 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2709 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2710 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2703 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2704 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2705 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2706 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2707 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2708 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2709 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2710 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2703 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2704 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2711 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2712 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2707 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2708 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2709 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2710 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2713 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2714 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2711 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2712 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2707 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2708 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2709 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2710 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2713 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2714 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2711 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2712 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2715 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_10 : Row 115 10 10 := by
  refine rowCons (realize seed2716 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2717 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2718 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2719 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2720 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2721 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2722 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2723 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2716 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2717 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2718 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2719 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2720 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2721 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2722 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2723 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2716 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2717 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2718 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2719 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2720 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2721 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2722 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2723 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2724 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2725 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2718 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2719 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2720 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2721 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2726 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2723 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2724 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2725 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2718 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2719 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2720 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2721 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2726 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2723 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2724 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2725 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2727 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_11 : Row 115 11 11 := by
  refine rowCons (realize seed2728 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2729 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2730 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2731 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2732 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2733 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2728 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2729 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2730 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2731 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2732 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2733 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2728 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2729 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2730 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2731 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2732 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2733 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2728 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2729 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2730 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2731 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2732 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2734 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2735 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2729 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2736 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2737 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2731 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2732 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2734 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2738 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2739 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_12 : Row 115 12 12 := by
  refine rowCons (realize seed2641 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2740 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2741 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2742 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2743 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2744 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2641 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2740 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2741 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2742 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2745 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2744 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2641 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2740 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2741 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2742 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2745 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2744 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2641 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2746 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2741 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2747 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2745 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2744 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2748 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2645 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2746 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2749 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2747 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2745 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2744 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_13 : Row 115 13 13 := by
  refine rowCons (realize seed2656 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2650 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2750 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2751 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2752 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2654 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2655 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2656 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2650 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2750 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2751 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2752 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2654 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2655 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2656 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2650 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2750 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2751 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2752 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2654 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2655 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2656 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2658 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2750 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2751 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2752 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2753 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2754 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2656 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2658 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2750 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2755 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2756 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2753 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_14 : Row 115 14 14 := by
  refine rowCons (realize seed2664 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2665 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2757 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2758 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2759 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2669 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2670 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2671 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2664 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2665 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2757 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2758 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2759 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2669 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2670 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2671 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2664 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2665 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2757 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2758 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2759 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2669 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2670 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2671 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2672 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2760 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2757 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2758 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2759 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2761 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2762 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2671 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2672 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2760 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2763 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2764 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2759 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_15 : Row 115 15 15 := by
  refine rowCons (realize seed2678 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2765 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2680 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2766 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2767 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2683 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2684 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2768 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2678 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2765 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2680 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2766 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2767 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2683 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2684 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2769 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2678 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2765 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2680 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2766 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2767 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2683 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2684 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2769 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2686 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2765 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2770 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2766 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2767 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2771 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2684 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2769 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2686 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2765 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2770 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2772 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_16 : Row 115 16 16 := by
  refine rowCons (realize seed2690 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2691 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2773 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2774 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2694 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2695 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2696 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2697 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2690 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2691 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2773 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2774 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2694 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2695 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2696 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2697 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2690 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2691 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2773 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2774 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2698 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2695 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2696 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2697 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2699 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2775 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2773 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2774 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2698 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2701 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2696 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2697 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2699 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2775 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_17 : Row 115 17 17 := by
  refine rowCons (realize seed2703 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2704 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2705 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2706 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2707 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2708 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2709 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2710 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2703 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2704 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2705 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2706 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2707 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2708 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2709 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2710 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2703 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2704 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2776 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2777 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2707 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2708 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2709 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2710 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2778 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2779 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2780 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2777 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2707 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2708 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2709 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2710 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2778 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_18 : Row 115 18 18 := by
  refine rowCons (realize seed2716 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2717 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2718 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2719 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2720 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2721 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2722 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2781 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2716 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2717 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2718 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2719 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2720 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2721 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2722 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2781 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2782 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2783 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2718 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2719 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2720 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2721 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2784 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2781 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2782 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2783 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2718 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2719 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2720 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2721 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2784 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_19 : Row 115 19 19 := by
  refine rowCons (realize seed2728 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2729 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2730 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2785 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2786 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2733 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2728 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2729 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2730 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2785 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2786 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2733 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2728 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2729 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2730 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2785 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2786 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2787 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2735 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2729 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2736 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2737 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2785 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_20 : Row 115 20 20 := by
  refine rowCons (realize seed2641 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2740 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2741 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2742 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2745 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2744 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2641 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2740 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2741 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2742 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2745 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2744 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2641 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2746 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2741 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2747 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2745 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2744 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2748 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2645 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2746 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_21 : Row 115 21 21 := by
  refine rowCons (realize seed2656 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2650 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2750 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2751 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2752 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2654 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2655 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2656 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2650 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2750 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2751 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2752 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2654 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2655 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2656 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2658 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2750 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2751 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2752 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2753 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2754 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2656 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2658 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_22 : Row 115 22 22 := by
  refine rowCons (realize seed2664 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2665 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2757 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2758 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2759 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2669 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2670 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2671 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2664 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2665 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2757 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2758 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2759 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2669 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2670 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2671 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2672 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2760 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2757 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2758 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2759 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2761 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2762 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2671 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2672 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_23 : Row 115 23 23 := by
  refine rowCons (realize seed2678 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2765 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2680 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2766 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2767 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2683 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2684 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2769 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2678 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2765 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2680 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2766 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2767 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2683 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2684 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2769 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2686 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2765 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2770 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2766 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2767 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2771 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2684 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2769 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_24 : Row 115 24 24 := by
  refine rowCons (realize seed2690 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2691 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2773 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2774 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2694 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2695 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2696 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2697 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2690 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2691 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2773 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2774 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2698 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2695 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2696 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2697 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2699 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2775 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2773 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2774 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2698 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2701 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_25 : Row 115 25 25 := by
  refine rowCons (realize seed2703 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2704 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2705 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2706 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2707 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2708 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2709 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2710 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2703 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2704 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2776 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2777 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2707 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2708 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2709 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2710 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2778 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2779 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2780 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2777 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2707 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_26 : Row 115 26 26 := by
  refine rowCons (realize seed2716 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2717 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2718 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2719 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2720 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2721 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2722 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2781 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2782 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2783 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2718 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2719 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2720 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2721 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2784 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2781 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2782 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2783 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2718 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_27 : Row 115 27 27 := by
  refine rowCons (realize seed2728 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2729 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2730 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2785 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2786 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2733 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2728 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2729 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2730 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2785 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2786 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2787 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2735 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2729 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_28 : Row 115 28 28 := by
  refine rowCons (realize seed2641 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2740 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2741 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2742 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2745 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2744 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2641 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2746 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2741 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2747 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2745 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2744 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_29 : Row 115 29 29 := by
  refine rowCons (realize seed2656 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2650 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2750 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2751 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2752 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2654 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2655 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2656 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2658 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2750 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2751 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2752 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2753 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_30 : Row 115 30 30 := by
  refine rowCons (realize seed2664 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2665 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2757 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2758 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2759 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2669 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2670 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2671 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2672 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2760 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2757 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2758 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2759 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_31 : Row 115 31 31 := by
  refine rowCons (realize seed2678 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2765 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2680 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2766 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2767 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2683 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2684 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2769 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2686 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2765 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2770 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2766 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_32 : Row 115 32 32 := by
  refine rowCons (realize seed2690 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2691 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2773 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2774 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2698 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2695 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2696 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2697 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2699 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2775 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_33 : Row 115 33 33 := by
  refine rowCons (realize seed2703 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2704 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2776 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2777 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2707 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2708 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2709 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2710 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2778 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_34 : Row 115 34 34 := by
  refine rowCons (realize seed2782 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2783 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2718 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2719 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2720 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2721 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2784 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_35 : Row 115 35 35 := by
  refine rowCons (realize seed2728 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2729 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2622 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2730 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2630 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2785 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_36 : Row 115 36 36 := by
  refine rowCons (realize seed2748 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2634 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2642 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2746 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_37 : Row 115 37 37 := by
  refine rowCons (realize seed2656 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2657 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2658 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base115_38 : Row 115 38 38 := by
  refine rowCons (realize seed2672 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri115 : Tri 115 3 := by
  refine triCons base115_3 ?_
  refine triCons base115_4 ?_
  refine triCons base115_5 ?_
  refine triCons base115_6 ?_
  refine triCons base115_7 ?_
  refine triCons base115_8 ?_
  refine triCons base115_9 ?_
  refine triCons base115_10 ?_
  refine triCons base115_11 ?_
  refine triCons base115_12 ?_
  refine triCons base115_13 ?_
  refine triCons base115_14 ?_
  refine triCons base115_15 ?_
  refine triCons base115_16 ?_
  refine triCons base115_17 ?_
  refine triCons base115_18 ?_
  refine triCons base115_19 ?_
  refine triCons base115_20 ?_
  refine triCons base115_21 ?_
  refine triCons base115_22 ?_
  refine triCons base115_23 ?_
  refine triCons base115_24 ?_
  refine triCons base115_25 ?_
  refine triCons base115_26 ?_
  refine triCons base115_27 ?_
  refine triCons base115_28 ?_
  refine triCons base115_29 ?_
  refine triCons base115_30 ?_
  refine triCons base115_31 ?_
  refine triCons base115_32 ?_
  refine triCons base115_33 ?_
  refine triCons base115_34 ?_
  refine triCons base115_35 ?_
  refine triCons base115_36 ?_
  refine triCons base115_37 ?_
  refine triCons base115_38 ?_
  exact endTri (by decide)

theorem base116_3 : Row 116 3 3 := by
  refine rowCons (realize seed2788 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2790 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2791 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2793 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2794 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2795 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2796 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2790 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2791 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2793 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2794 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2795 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2796 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2790 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2791 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2793 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2794 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2795 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2796 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2790 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2791 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2793 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2794 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2795 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2796 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2797 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2791 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2793 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2794 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2795 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2796 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2798 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2797 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2799 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2800 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2801 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2794 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2802 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2796 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2798 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2803 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2804 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2800 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2801 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_4 : Row 116 4 4 := by
  refine rowCons (realize seed2805 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2807 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2808 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2810 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2811 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2812 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2805 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2807 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2808 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2810 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2811 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2812 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2805 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2807 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2808 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2810 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2811 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2812 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2805 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2807 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2808 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2810 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2811 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2812 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2805 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2807 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2808 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2810 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2811 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2813 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2814 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2815 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2807 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2808 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2816 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2810 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2817 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2813 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2814 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2815 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2807 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2808 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2816 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_5 : Row 116 5 5 := by
  refine rowCons (realize seed2818 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2820 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2821 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2822 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2823 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2824 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2825 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2826 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2820 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2821 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2822 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2823 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2824 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2825 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2826 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2820 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2821 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2822 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2823 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2824 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2825 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2826 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2820 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2821 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2822 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2823 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2824 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2825 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2826 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2820 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2827 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2822 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2823 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2824 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2828 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2826 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2829 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2820 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2827 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2822 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2830 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2824 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2828 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2831 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2829 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2820 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_6 : Row 116 6 6 := by
  refine rowCons (realize seed2832 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2833 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2834 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2835 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2836 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2837 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2838 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2839 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2832 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2840 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2834 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2835 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2836 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2837 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2838 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2839 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2832 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2840 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2834 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2835 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2836 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2837 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2838 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2839 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2832 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2840 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2834 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2835 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2836 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2837 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2838 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2839 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2841 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2840 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2834 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2835 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2836 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2837 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2842 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2839 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2841 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2840 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2843 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2835 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2844 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2845 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2846 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2847 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2848 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2849 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_7 : Row 116 7 7 := by
  refine rowCons (realize seed2850 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2851 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2852 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2853 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2854 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2855 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2856 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2857 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2858 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2851 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2852 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2853 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2854 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2855 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2856 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2857 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2858 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2851 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2852 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2853 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2854 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2855 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2856 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2857 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2858 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2851 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2852 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2853 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2854 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2855 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2856 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2857 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2858 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2859 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2852 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2853 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2860 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2855 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2856 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2861 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2858 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2859 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2862 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2853 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2860 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2855 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2863 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2864 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_8 : Row 116 8 8 := by
  refine rowCons (realize seed2865 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2866 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2867 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2868 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2869 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2870 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2871 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2872 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2865 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2866 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2867 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2873 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2869 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2870 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2871 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2872 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2865 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2866 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2867 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2873 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2869 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2870 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2871 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2872 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2865 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2866 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2867 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2873 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2869 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2870 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2871 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2872 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2865 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2866 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2867 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2873 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2874 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2870 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2871 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2872 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2875 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2876 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2877 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2873 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2874 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2878 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2879 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_9 : Row 116 9 9 := by
  refine rowCons (realize seed2880 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2881 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2882 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2883 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2884 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2885 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2886 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2887 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2880 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2888 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2882 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2883 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2884 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2885 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2886 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2887 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2880 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2888 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2882 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2883 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2884 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2885 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2886 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2887 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2880 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2888 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2882 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2883 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2884 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2885 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2886 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2887 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2880 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2888 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2889 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2890 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2884 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2885 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2886 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2887 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2891 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2888 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2889 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2890 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2892 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_10 : Row 116 10 10 := by
  refine rowCons (realize seed2893 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2894 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2895 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2896 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2897 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2898 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2899 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2900 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2893 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2894 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2895 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2896 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2897 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2898 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2899 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2900 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2893 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2894 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2895 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2896 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2897 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2898 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2899 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2900 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2893 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2894 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2895 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2896 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2897 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2898 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2899 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2900 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2893 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2901 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2902 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2896 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2903 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2898 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2904 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2900 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2905 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2906 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2907 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2908 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_11 : Row 116 11 11 := by
  refine rowCons (realize seed2909 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2790 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2799 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2910 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2911 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2795 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2909 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2790 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2799 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2910 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2911 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2795 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2909 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2790 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2799 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2910 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2911 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2795 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2909 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2797 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2799 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2910 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2911 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2795 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2909 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2912 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2797 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2799 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2913 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2910 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2911 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2914 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2915 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2916 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_12 : Row 116 12 12 := by
  refine rowCons (realize seed2917 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2918 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2919 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2920 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2811 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2812 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2917 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2918 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2919 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2920 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2811 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2812 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2917 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2918 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2919 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2920 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2811 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2812 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2917 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2918 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2919 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2920 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2811 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2921 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2922 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2923 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2924 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2919 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2925 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2926 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2927 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2928 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2922 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_13 : Row 116 13 13 := by
  refine rowCons (realize seed2826 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2929 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2821 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2930 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2931 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2932 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2825 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2826 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2929 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2821 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2930 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2931 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2932 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2825 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2826 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2929 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2821 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2930 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2931 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2932 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2825 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2826 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2929 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2827 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2930 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2931 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2933 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2934 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2826 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2935 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2936 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2827 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2930 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2937 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2933 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_14 : Row 116 14 14 := by
  refine rowCons (realize seed2832 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2938 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2939 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2940 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2836 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2837 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2838 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2839 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2832 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2849 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2939 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2940 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2836 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2837 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2838 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2839 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2832 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2849 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2939 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2940 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2836 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2837 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2838 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2839 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2841 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2849 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2939 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2940 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2836 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2837 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2842 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2839 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2841 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2849 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2939 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2941 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2942 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2845 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_15 : Row 116 15 15 := by
  refine rowCons (realize seed2943 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2851 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2862 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2944 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2854 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2945 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2856 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2946 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2943 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2851 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2862 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2944 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2854 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2945 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2856 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2946 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2943 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2851 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2862 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2944 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2854 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2945 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2856 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2946 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2943 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2947 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2862 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2944 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2948 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2945 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2856 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2946 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2943 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2949 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2862 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2944 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_16 : Row 116 16 16 := by
  refine rowCons (realize seed2865 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2866 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2867 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2873 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2869 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2870 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2871 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2872 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2865 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2866 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2867 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2873 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2869 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2870 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2871 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2872 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2865 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2866 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2867 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2873 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2869 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2870 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2871 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2872 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2865 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2866 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2867 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2873 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2874 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2870 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2871 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2872 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2950 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2876 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2951 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_17 : Row 116 17 17 := by
  refine rowCons (realize seed2880 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2952 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2882 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2883 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2884 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2885 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2953 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2887 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2880 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2954 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2882 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2883 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2884 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2885 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2953 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2887 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2880 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2954 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2882 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2883 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2884 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2885 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2953 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2887 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2880 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2954 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2955 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2956 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2884 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2885 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2953 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2887 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2891 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_18 : Row 116 18 18 := by
  refine rowCons (realize seed2893 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2894 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2895 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2896 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2897 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2898 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2899 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2900 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2893 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2894 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2895 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2896 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2897 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2898 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2899 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2900 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2893 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2894 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2895 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2896 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2897 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2898 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2899 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2900 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2893 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2901 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2902 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2896 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2957 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2898 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2904 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2900 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_19 : Row 116 19 19 := by
  refine rowCons (realize seed2909 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2790 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2799 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2910 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2911 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2795 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2909 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2790 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2799 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2910 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2911 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2795 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2909 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2797 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2799 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2910 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2911 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2795 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2909 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2912 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2797 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2799 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2913 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2910 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_20 : Row 116 20 20 := by
  refine rowCons (realize seed2917 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2918 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2919 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2920 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2811 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2812 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2917 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2918 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2919 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2920 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2811 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2812 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2917 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2918 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2919 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2920 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2811 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2921 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2922 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2923 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2924 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2919 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2958 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_21 : Row 116 21 21 := by
  refine rowCons (realize seed2826 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2929 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2821 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2930 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2931 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2932 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2825 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2826 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2929 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2821 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2930 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2931 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2932 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2825 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2826 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2929 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2827 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2930 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2931 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2933 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2934 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2826 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2935 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2936 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_22 : Row 116 22 22 := by
  refine rowCons (realize seed2832 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2849 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2939 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2940 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2836 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2837 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2838 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2839 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2832 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2849 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2939 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2940 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2836 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2837 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2838 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2839 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2841 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2849 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2939 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2940 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2836 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2837 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2842 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2839 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2841 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2849 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_23 : Row 116 23 23 := by
  refine rowCons (realize seed2943 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2851 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2862 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2944 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2854 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2945 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2856 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2946 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2943 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2851 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2862 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2944 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2854 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2945 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2856 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2946 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2943 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2947 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2862 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2944 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2948 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2945 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2856 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2946 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_24 : Row 116 24 24 := by
  refine rowCons (realize seed2865 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2866 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2867 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2873 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2869 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2870 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2871 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2872 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2865 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2866 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2867 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2873 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2869 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2870 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2871 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2872 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2865 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2866 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2867 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2873 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2874 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2870 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2871 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_25 : Row 116 25 25 := by
  refine rowCons (realize seed2880 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2954 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2882 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2883 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2884 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2885 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2953 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2887 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2880 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2954 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2882 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2883 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2884 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2885 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2953 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2887 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2880 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2954 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2955 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2956 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2884 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_26 : Row 116 26 26 := by
  refine rowCons (realize seed2893 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2894 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2895 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2896 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2897 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2898 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2899 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2900 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2893 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2894 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2895 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2896 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2897 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2898 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2899 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2900 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2893 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2901 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2902 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2896 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_27 : Row 116 27 27 := by
  refine rowCons (realize seed2909 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2790 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2799 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2910 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2911 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2795 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2909 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2797 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2799 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2910 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2911 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2795 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2909 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2912 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_28 : Row 116 28 28 := by
  refine rowCons (realize seed2917 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2918 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2919 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2920 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2811 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2812 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2917 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2918 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2919 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2920 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2811 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2921 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2922 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_29 : Row 116 29 29 := by
  refine rowCons (realize seed2826 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2929 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2821 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2930 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2931 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2932 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2825 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2826 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2929 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2827 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2930 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2931 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2933 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_30 : Row 116 30 30 := by
  refine rowCons (realize seed2832 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2849 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2939 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2940 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2836 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2837 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2838 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2839 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2841 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2849 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2939 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2940 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2836 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2837 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_31 : Row 116 31 31 := by
  refine rowCons (realize seed2943 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2851 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2862 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2944 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2854 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2945 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2856 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2946 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2943 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2947 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2862 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2944 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_32 : Row 116 32 32 := by
  refine rowCons (realize seed2865 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2866 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2867 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2873 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2869 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2870 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2871 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2872 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2865 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2866 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2867 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_33 : Row 116 33 33 := by
  refine rowCons (realize seed2880 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2954 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2882 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2883 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2884 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2885 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2953 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2887 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2880 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_34 : Row 116 34 34 := by
  refine rowCons (realize seed2893 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2894 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2895 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2896 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2897 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2898 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2899 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2900 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_35 : Row 116 35 35 := by
  refine rowCons (realize seed2909 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2789 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2797 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2799 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2792 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2910 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_36 : Row 116 36 36 := by
  refine rowCons (realize seed2917 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2806 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2918 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2919 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2809 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_37 : Row 116 37 37 := by
  refine rowCons (realize seed2826 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2819 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2929 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base116_38 : Row 116 38 38 := by
  refine rowCons (realize seed2841 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2849 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri116 : Tri 116 3 := by
  refine triCons base116_3 ?_
  refine triCons base116_4 ?_
  refine triCons base116_5 ?_
  refine triCons base116_6 ?_
  refine triCons base116_7 ?_
  refine triCons base116_8 ?_
  refine triCons base116_9 ?_
  refine triCons base116_10 ?_
  refine triCons base116_11 ?_
  refine triCons base116_12 ?_
  refine triCons base116_13 ?_
  refine triCons base116_14 ?_
  refine triCons base116_15 ?_
  refine triCons base116_16 ?_
  refine triCons base116_17 ?_
  refine triCons base116_18 ?_
  refine triCons base116_19 ?_
  refine triCons base116_20 ?_
  refine triCons base116_21 ?_
  refine triCons base116_22 ?_
  refine triCons base116_23 ?_
  refine triCons base116_24 ?_
  refine triCons base116_25 ?_
  refine triCons base116_26 ?_
  refine triCons base116_27 ?_
  refine triCons base116_28 ?_
  refine triCons base116_29 ?_
  refine triCons base116_30 ?_
  refine triCons base116_31 ?_
  refine triCons base116_32 ?_
  refine triCons base116_33 ?_
  refine triCons base116_34 ?_
  refine triCons base116_35 ?_
  refine triCons base116_36 ?_
  refine triCons base116_37 ?_
  refine triCons base116_38 ?_
  exact endTri (by decide)

end Ober
