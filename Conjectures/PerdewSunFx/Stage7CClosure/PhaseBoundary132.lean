import Stage7CClosure.PhaseOrigin
namespace Stage7C.Phase
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768
def data132 : Edge := ⟨2114678200,2147483648,⟨42407748053733068056558592464969293587238784246911058322510604734182434275328,42407748053733068056558592464969293587238784246911058322510604734182434275328⟩,⟨42407748053733068056558592464969293587238784246911058322510604734182434275328,42407748053733068056558592464969293587238784246911058322510604734182434275328⟩,0x6212c2e9f4fec685fc642000000000000000000061cad9285779be19416d7d79b000000000000000ae246e30ce3229cb6614e43e7000000000000001469f12e578a8702607fa3796a0000000000000022ab910a2113160f54785d225600000000000000359ef6bcf8723d3fa9e6c7dffe000000000000004d3bde6847d9f3e761a7be4b1f000000000000006979f0332aeeb3f85fd5079af4000000000000008a50c076133e904bc03147f2ae00000000000000afb7cfe73ae85f72f785b43bb600000000000000d9a68bc7e559354ad5b22cc4450000000000000108144e126dfd82737965bfd145000000000000013af85da924ba26d6ba009b7dbe000000000000017249ee85f7f892f265eb447df700000000000001ae0021eaec07ba132d20ed18a900000000000001ee1206935f8a157496bc1cc54d00000000000002327698e61c9f4cb51c5e4d0000⟩

private theorem node132_00 : onEdge data132 0 = true := by decide +kernel
private theorem node132_01 : onEdge data132 1 = true := by decide +kernel
private theorem node132_02 : onEdge data132 2 = true := by decide +kernel
private theorem node132_03 : onEdge data132 3 = true := by decide +kernel
private theorem node132_04 : onEdge data132 4 = true := by decide +kernel
private theorem node132_05 : onEdge data132 5 = true := by decide +kernel
private theorem node132_06 : onEdge data132 6 = true := by decide +kernel
private theorem node132_07 : onEdge data132 7 = true := by decide +kernel
private theorem node132_08 : onEdge data132 8 = true := by decide +kernel
private theorem node132_09 : onEdge data132 9 = true := by decide +kernel
private theorem node132_10 : onEdge data132 10 = true := by decide +kernel
private theorem node132_11 : onEdge data132 11 = true := by decide +kernel
private theorem node132_12 : onEdge data132 12 = true := by decide +kernel
private theorem node132_13 : onEdge data132 13 = true := by decide +kernel
private theorem node132_14 : onEdge data132 14 = true := by decide +kernel
private theorem node132_15 : onEdge data132 15 = true := by decide +kernel
private theorem node132_16 : onEdge data132 16 = true := by decide +kernel

theorem origin132 : each (onEdge data132) 17 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,node132_00⟩,node132_01⟩,node132_02⟩,node132_03⟩,node132_04⟩,node132_05⟩,node132_06⟩,node132_07⟩,node132_08⟩,node132_09⟩,node132_10⟩,node132_11⟩,node132_12⟩,node132_13⟩,node132_14⟩,node132_15⟩,node132_16⟩

end Stage7C.Phase
