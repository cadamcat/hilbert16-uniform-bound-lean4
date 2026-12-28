import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.StripWindowTopology
import Hilbert16.Separation.Pending.TerminalFamilySlice
import Hilbert16.Separation.Pending.TerminalInnerSlice
import Hilbert16.Separation.Pending.TerminalValueLocal
/-!
# The glued terminal value on the closed inner wedge

The closure of a terminal family's domain stays inside the two open terminal coupled
domains past the isolation's left edge. Hence the glued value is C1 on the domain,
continuous and bounded by the family bound on its closure, and the last free logarithm
is holomorphic near that closure.
Source: 03-separation.tex:435–500,1118–1147,1168–1197,1410–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

private theorem terminalFamily_closure_subset_box
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ) :
    closure (A.domain q) ⊆
      {z : ℂ | A.left q ≤ z.re ∧
        -((A.isolated q).narrowing.geometry.room false p).good z.re ≤ z.im ∧
        z.im ≤ ((A.isolated q).narrowing.geometry.room true p).good z.re} := by
  let I := A.isolated q
  let G := I.narrowing.geometry
  let gF := (G.room false p).good
  let gT := (G.room true p).good
  have hcont_gF : Continuous gF := (G.room false p).continuous_good
  have hcont_gT : Continuous gT := (G.room true p).continuous_good
  have hla : A.left q + 1 < A.left q + 2 := by linarith
  have hray : (A.left q : ℂ) ∈ terminalCoupledDomain G true p :=
    I.ray_covered true (A.left q) (A.left_after q)
  have hstart : G.commonStart < A.left q := by
    have h := ((terminal_inner_slice G true p).2.1 (A.left q : ℂ)).mp hray
    simpa using h.1
  have hfg : ∀ u, A.left q < u → -gF u < gT u := by
    intro u hu
    have hu_start : G.commonStart < u := hstart.trans hu
    have hstart_F : (G.room false p).start < u := by
      rw [G.common_start]
      exact hu_start
    have hstart_T : (G.room true p).start < u := by
      rw [G.common_start]
      exact hu_start
    have hgF_pos : 0 < gF u := ((G.room false p).collar_small u hstart_F).1
    have hgT_pos : 0 < gT u := ((G.room true p).collar_small u hstart_T).1
    linarith
  have htopo := (strip_window_topology (a := A.left q + 2) hcont_gF hcont_gT hla hfg).2.1
  have hdom_eq : A.domain q = {z : ℂ | A.left q < z.re ∧ -gF z.re < z.im ∧ z.im < gT z.re} := by
    ext z
    exact terminalFamily_domain_slice A q z
  rw [← hdom_eq] at htopo
  exact htopo

private theorem terminalFamily_closure_mem_coupled
    (A : ControlledTerminalFamily V p ell a last) (q : ℕ)
    (z : ℂ) (hz : z ∈ closure (A.domain q)) :
    (A.isolated q).left < z.re ∧
      ∃ sign, z ∈ terminalCoupledDomain (A.isolated q).narrowing.geometry sign p := by
  let I := A.isolated q
  let G := I.narrowing.geometry
  let gF := (G.room false p).good
  let gT := (G.room true p).good
  let r : Fin m := ⟨0, p.pos⟩
  have hbox := terminalFamily_closure_subset_box A q hz
  have hleft_A : A.left q ≤ z.re := hbox.1
  have h_gF : -gF z.re ≤ z.im := hbox.2.1
  have h_gT : z.im ≤ gT z.re := hbox.2.2
  have hleft : I.left < z.re := (A.left_after q).trans_le hleft_A
  have hray : (A.left q : ℂ) ∈ terminalCoupledDomain G true p :=
    I.ray_covered true (A.left q) (A.left_after q)
  have hstart : G.commonStart < A.left q := by
    have h := ((terminal_inner_slice G true p).2.1 (A.left q : ℂ)).mp hray
    simpa using h.1
  have hstart_z : G.commonStart < z.re := hstart.trans_le hleft_A
  have hcollar_T : 0 < (G.room true p).collarWidth z.re := by
    have h : (G.room true p).start < z.re := by rw [G.common_start]; exact hstart_z
    exact (G.room true p).collar_positive z.re h
  have hcollar_F : 0 < (G.room false p).collarWidth z.re := by
    have h : (G.room false p).start < z.re := by rw [G.common_start]; exact hstart_z
    exact (G.room false p).collar_positive z.re h
  have hroot_T : (G.room true r).lower z.re < 0 := by
    have hstart_r : (G.room true r).start < z.re := by rw [G.common_start]; exact hstart_z
    have hdom := G.root_ray r rfl true z.re hstart_r
    have hlower := hdom.2.1
    simpa [signedHeight, lateralSign] using hlower
  have hroot_F : (G.room false r).lower z.re < 0 := by
    have hstart_r : (G.room false r).start < z.re := by rw [G.common_start]; exact hstart_z
    have hdom := G.root_ray r rfl false z.re hstart_r
    have hlower := hdom.2.1
    simpa [signedHeight, lateralSign] using hlower
  refine ⟨hleft, ?_⟩
  by_cases hcase : (G.room true r).lower z.re < z.im
  · refine ⟨true, ?_⟩
    rw [(terminal_inner_slice G true p).2.1]
    refine ⟨hstart_z, ?_, ?_⟩
    · simpa [signedHeight, lateralSign] using hcase
    · have : signedHeight true z = z.im := by simp [signedHeight, lateralSign]
      rw [this]
      linarith
  · refine ⟨false, ?_⟩
    rw [(terminal_inner_slice G false p).2.1]
    refine ⟨hstart_z, ?_, ?_⟩
    · have hcase_le : z.im ≤ (G.room true r).lower z.re := not_lt.mp hcase
      have : signedHeight false z = -z.im := by simp [signedHeight, lateralSign]
      rw [this]
      have him_neg : z.im < 0 := hcase_le.trans_lt hroot_T
      have hpos : 0 < -z.im := by linarith
      exact hroot_F.trans hpos
    · have : signedHeight false z = -z.im := by simp [signedHeight, lateralSign]
      rw [this]
      linarith

/-- The closed inner wedge of a terminal family lies in the two terminal coupled domains;
the glued value is C1 there, continuous and bounded on the closure, and the last free
logarithm is holomorphic near the closure.
Source: 03-separation.tex:435–500,1118–1147,1168–1197,1410–1427. -/
theorem terminalFamily_value_closure (A : ControlledTerminalFamily V p ell a last) (q : ℕ) :
    (∀ z ∈ closure (A.domain q), (A.isolated q).left < z.re ∧
      ∃ sign, z ∈ terminalCoupledDomain (A.isolated q).narrowing.geometry sign p) ∧
    ContDiffOn ℝ 1 (A.value q) (A.domain q) ∧
    ContinuousOn (A.value q) (closure (A.domain q)) ∧
    (∀ z ∈ closure (A.domain q), ‖A.value q z‖ ≤ A.bound) ∧
    AnalyticOnNhd ℂ (A.coordinate q) (closure (A.domain q)) := by
  let I := A.isolated q
  let G := I.narrowing.geometry
  let P := I.next.test.path
  have h1 : ∀ z ∈ closure (A.domain q), (A.isolated q).left < z.re ∧
      ∃ sign, z ∈ terminalCoupledDomain (A.isolated q).narrowing.geometry sign p :=
    terminalFamily_closure_mem_coupled A q
  have h2 : ContDiffOn ℝ 1 (A.value q) (A.domain q) := by
    intro z hz
    have hz_inner : ∃ sign, z ∈ terminalInnerSide I sign := hz.1
    rcases hz_inner with ⟨sign, hz_side⟩
    have hz_cd : z ∈ terminalCoupledDomain G sign p := hz_side.1
    have h_eq : A.value q =ᶠ[𝓝 z] I.value sign :=
      terminalFamily_value_local A q sign z hz_cd
    have h_diff_I : ContDiffAt ℝ 1 (I.value sign) z :=
      (I.smooth sign).contDiffAt ((I.domain_open sign).mem_nhds hz_cd)
    have h_diff_A : ContDiffAt ℝ 1 (A.value q) z :=
      h_diff_I.congr_of_eventuallyEq h_eq
    exact h_diff_A.contDiffWithinAt
  have h3 : ContinuousOn (A.value q) (closure (A.domain q)) := by
    intro z hz
    have hz_cd_ex := (h1 z hz).2
    rcases hz_cd_ex with ⟨sign, hz_cd⟩
    have h_eq : A.value q =ᶠ[𝓝 z] I.value sign :=
      terminalFamily_value_local A q sign z hz_cd
    have h_diff_I : ContDiffAt ℝ 1 (I.value sign) z :=
      (I.smooth sign).contDiffAt ((I.domain_open sign).mem_nhds hz_cd)
    have h_diff_A : ContDiffAt ℝ 1 (A.value q) z :=
      h_diff_I.congr_of_eventuallyEq h_eq
    exact h_diff_A.continuousAt.continuousWithinAt
  have h4 : ∀ z ∈ closure (A.domain q), ‖A.value q z‖ ≤ A.bound := by
    intro z hz
    have ⟨hle, sign, hz_cd⟩ := h1 z hz
    have h_eq : A.value q =ᶠ[𝓝 z] I.value sign :=
      terminalFamily_value_local A q sign z hz_cd
    have hz_eq : A.value q z = I.value sign z := h_eq.eq_of_nhds
    rw [hz_eq]
    have h_bounded : ‖I.value sign z‖ ≤ I.constant := I.bounded sign z hz_cd hle
    exact h_bounded.trans (A.constant_bound q)
  have h5 : AnalyticOnNhd ℂ (A.coordinate q) (closure (A.domain q)) := by
    intro z hz
    have ⟨_, sign, hz_cd⟩ := h1 z hz
    have hz_coup : z ∈ coupledDomain G sign p := hz_cd.1
    rcases hz_coup with ⟨j, _, hz_room, _⟩
    have hz_path : z ∈ P.domain := G.path_domain sign j hz_room
    have han_all := P.freeLog_analytic z hz_path
    exact analyticAt_pi_iff.mp han_all I.lastFree
  exact ⟨h1, h2, h3, h4, h5⟩

end Hilbert16.Separation
