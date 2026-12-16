import Stage7CClosure.PhaseOrigin
namespace Stage7C.Phase
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768
def data125 : Edge := ⟨1544252856,1628138936,⟨42232589356146648178969911803474644108551507276552164616336840781882544480799,42232589356146648178969911803474644108551507276552164616336840781882544480800⟩,⟨42306373915276691603357619237371301624782760195752246088029950280850865039653,42306373915276691603357619237371301624782760195752246088029950280850865039654⟩,0xd5ff14d711e8d7ffd79ba68f0000000000000000d6db6ab0bc00bc7413d54edae174000000000000d7a2baeeb2ad96e7c8a2b8e08f4d000000000000d854e65bdbd272837137392ec558000000000000d8f1d4207210f4e351986395e398000000000000d97971d355e36159475717ce9954000000000000d9ebb389507d48c16cf9258f7ba3000000000000da4893e22eae6d9c9564b4aea32e000000000000da9014139a002f93f7c627d1326f000000000000dac23bf1965c3fe8950c704e1e58000000000000dadf19f48abe689447d91506a9c2000000000000dae6c33cbbc5f93de390de8b3f9f000000000000dad953931f714baadd9f07c16d1b000000000000dab6ed6771ea40504093dac75878000000000000da7fb9cb74112ca95f1d4df29158000000000000da33e86b3d682332cbbf0abe317c000000000000d9d3af828c266b105fb51de90000⟩

private theorem node125_00 : onEdge data125 0 = true := by decide +kernel
private theorem node125_01 : onEdge data125 1 = true := by decide +kernel
private theorem node125_02 : onEdge data125 2 = true := by decide +kernel
private theorem node125_03 : onEdge data125 3 = true := by decide +kernel
private theorem node125_04 : onEdge data125 4 = true := by decide +kernel
private theorem node125_05 : onEdge data125 5 = true := by decide +kernel
private theorem node125_06 : onEdge data125 6 = true := by decide +kernel
private theorem node125_07 : onEdge data125 7 = true := by decide +kernel
private theorem node125_08 : onEdge data125 8 = true := by decide +kernel
private theorem node125_09 : onEdge data125 9 = true := by decide +kernel
private theorem node125_10 : onEdge data125 10 = true := by decide +kernel
private theorem node125_11 : onEdge data125 11 = true := by decide +kernel
private theorem node125_12 : onEdge data125 12 = true := by decide +kernel
private theorem node125_13 : onEdge data125 13 = true := by decide +kernel
private theorem node125_14 : onEdge data125 14 = true := by decide +kernel
private theorem node125_15 : onEdge data125 15 = true := by decide +kernel
private theorem node125_16 : onEdge data125 16 = true := by decide +kernel

theorem origin125 : each (onEdge data125) 17 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,node125_00⟩,node125_01⟩,node125_02⟩,node125_03⟩,node125_04⟩,node125_05⟩,node125_06⟩,node125_07⟩,node125_08⟩,node125_09⟩,node125_10⟩,node125_11⟩,node125_12⟩,node125_13⟩,node125_14⟩,node125_15⟩,node125_16⟩

end Stage7C.Phase
