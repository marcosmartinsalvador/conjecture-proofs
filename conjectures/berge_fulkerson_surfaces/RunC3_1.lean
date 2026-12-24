import conjectures.berge_fulkerson_surfaces.TabC3

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false

namespace BFS

noncomputable section

theorem exC3_0 : exr cC3 16 [0x20203030101020203030101020203030101020203030101020203030101020203030101020203030101020203030101020203030101020203030101020203030101020203030101020203030101020203030101020203030101020203030101] 0 = true := by decide +kernel

def goC3 : St := nx (lf cC3 16 [0, 9, 14])
theorem goC3_ok : goC3 [0, 0xf] (fun _ => true) = true := by decide +kernel

end

end BFS
