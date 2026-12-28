import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.CollarScaleLower
import Hilbert16.PackageProofs.TerminalIsolation.JetNormBounds
import Hilbert16.PackageProofs.TerminalIsolation.TerminalCoordinate
/-!
# Exponential bounds for the scaled transition remainder

One actual finite transition budget gives one constant, precision and left
edge for all requested independent derivative words. The free multiplier
is differentiated before substituting the path, and the good collar gives
a fixed positive comparison between the scale real part and the join cost.
Source: 03-separation.tex:132–147,1065–1116; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem terminalRoom_collar_subset_fringe {sign : Bool} (B : BandRoom sign) :
    B.collar ⊆ B.fringe := by
  intro z hz
  refine ⟨hz.1, ?_, ?_⟩
  · have hleft : -(B.collarWidth z.re) < signedHeight sign z - B.good z.re :=
      (abs_lt.mp hz.2).1
    linarith
  · have hstart : B.start < z.re := hz.1.1
    have hright : signedHeight sign z - B.good z.re < B.collarWidth z.re :=
      (abs_lt.mp hz.2).2
    have hside : B.good z.re + B.collarWidth z.re < B.side z.re := by
      have hord := B.ordered z.re hstart
      have hwidth : 0 < B.sideWidth z.re := B.side_positive z.re hstart
      linarith
    linarith

/-- The same actual transition controls every local reading with its jets;
all constants are chosen before the collar point and the reading. -/
theorem exists_scaled_transition_jet_bound {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (sign : Bool) (a budget : ℝ)
    (lastFree : Fin k) (hlast : F.freeNode lastFree = p) (hab : a < budget)
    (hrequest : (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈
      G.request.transitions) :
    ∃ constant precision left : ℝ, 0 < constant ∧ 0 < precision ∧
      G.test.path.start < left ∧
      ∀ z, z ∈ (G.test.geometry.room sign p).collar → left < z.re →
      ∀ (W : Set (ComplexSpace (n + k))) (f : ComplexSpace (n + k) → ℂ),
      IsOpen W → G.test.input z ∈ W → ContDiffOn ℝ (⊤ : ℕ∞) f W →
      (∀ q ∈ G.request.derivatives, complexIndependentJet q f (G.test.input z) =
        ((G.coupled.bounds.transition
          (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m)
          hrequest).evaluation ()).jet q z) →
      ∀ word ∈ G.request.derivatives,
        ‖complexIndependentJet word
          (fun x => Complex.exp ((a : ℂ) * x (Fin.natAdd n lastFree)) * f x)
          (G.test.input z)‖ ≤
          constant * Real.exp (-precision * G.test.path.joinCost p z.re) := by
  classical
  have ready : ∀ᶠ u in atTop, G.control.far.threshold.Ready G.test.path u := by
    change ∀ᶠ u in atTop, ∀ e ∈ G.control.far.threshold.comparisons,
      e.2 ≤ e.1.eval G.test.path u
    apply (eventually_all_finite (List.finite_toSet G.control.far.threshold.comparisons)).mpr
    intro e he
    obtain ⟨t, ht, hexpr⟩ := G.control.far.expressions e he
    have hb := ((V.state G.history).family.comparisons_diverge () t ht).eventually
      (eventually_ge_atTop e.2)
    rw [← hexpr] at hb
    exact hb
  obtain ⟨readyStart, hready⟩ := eventually_atTop.mp
    (ready.and (eventually_ge_atTop (G.test.workingAnchor - G.request.backstep)))
  have error_small : ∀ᶠ u in atTop, G.test.geometry.error.value u ≤ (1 : ℝ) / 100 :=
    G.test.geometry.error.tends_zero.eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
  obtain ⟨errorStart, herror⟩ := eventually_atTop.mp error_small
  let left := max readyStart (max errorStart G.test.path.start) + 1
  have hleftReady : readyStart < left := by
    dsimp [left]
    linarith [le_max_left readyStart (max errorStart G.test.path.start)]
  have hleftError : errorStart < left := by
    dsimp [left]
    linarith [le_max_left errorStart G.test.path.start,
      le_max_right readyStart (max errorStart G.test.path.start)]
  have hleftPath : G.test.path.start < left := by
    dsimp [left]
    linarith [le_max_right errorStart G.test.path.start,
      le_max_right readyStart (max errorStart G.test.path.start)]
  let margin := Real.exp (-(1 / 100 : ℝ)) * G.test.geometry.epsilon p / 2
  have hmargin : 0 < margin :=
    div_pos (mul_pos (Real.exp_pos _) (G.test.geometry.epsilon_positive p)) (by norm_num)
  let precision := (budget - a) * margin
  have hprecision : 0 < precision := mul_pos (sub_pos.mpr hab) hmargin
  let weight := fun w : List (ComplexDerivativeSlot (n + k)) =>
    (2 : ℝ) ^ w.length * max 1 |a| ^ w.length
  have hweight : ∀ w, 0 ≤ weight w := fun w => mul_nonneg
    (pow_nonneg (by norm_num) _) (pow_nonneg (le_trans (by norm_num) (le_max_left 1 |a|)) _)
  let total := ∑ w ∈ G.request.derivatives, weight w
  have htotal : 0 ≤ total := Finset.sum_nonneg fun w _ => hweight w
  let constant := (1 + total) * G.coupled.bounds.constant
  have hconstant : 0 < constant :=
    mul_pos (by linarith) G.coupled.bounds.constant_positive
  refine ⟨constant, precision, left, hconstant, hprecision, hleftPath, ?_⟩
  intro z hz hzleft W f hW hxW hf hjet word hword
  let Tr := G.coupled.bounds.transition
    (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) hrequest
  let Z := (G.test.geometry.determination sign p).scale p z
  have hzfringe := terminalRoom_collar_subset_fringe (G.test.geometry.room sign p) hz
  obtain ⟨hr, hw⟩ := hready z.re (hleftReady.trans hzleft).le
  have hreadyBounds := G.control.far.packet_ready () z.re hr
  have herrorZ := herror z.re (hleftError.trans hzleft).le
  have hrate := G.test.geometry.rates_positive sign p z.re hz.1.1
  have hthin := terminalQuarterCollarThin (G.test.path.rate p z.re)
    (G.test.geometry.epsilon p) ((G.test.geometry.room sign p).collarWidth z.re)
    (G.test.geometry.error.value z.re) hrate (G.test.geometry.epsilon_positive p).le
    (G.test.geometry.error.nonnegative z.re) herrorZ
    (G.test.geometry.collar_width_quarter sign p z.re hz.1.1)
  have hscale := terminalCollarScale_re_lower G.test.geometry sign p z hz hthin
  have hjoin : 0 ≤ G.test.path.joinCost p z.re := by
    change 0 ≤ Real.exp (G.test.path.referenceLog p z.re) / G.test.path.rate p z.re
    exact div_nonneg (Real.exp_pos _).le hrate.le
  have hmarginLe : margin ≤
      Real.exp (-G.test.geometry.error.value z.re) * G.test.geometry.epsilon p / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [herrorZ])) (G.test.geometry.epsilon_positive p).le
  have hRe : margin * G.test.path.joinCost p z.re ≤ Z.re := by
    calc
      _ ≤ (Real.exp (-G.test.geometry.error.value z.re) * G.test.geometry.epsilon p / 2) *
          G.test.path.joinCost p z.re := mul_le_mul_of_nonneg_right hmarginLe hjoin
      _ = Real.exp (-G.test.geometry.error.value z.re) * G.test.geometry.epsilon p *
          G.test.path.joinCost p z.re / 2 := by ring
      _ ≤ Z.re := hscale
  have hcoord : (G.test.input z) (Fin.natAdd n lastFree) = Z := by
    dsimp only [Z]
    rw [terminal_scale_eq_free G.test.geometry hlast sign p hz.1]
    simp [PacketTest.input]
  have hsub : ∀ q, q.Sublist word → ‖complexIndependentJet q f (G.test.input z)‖ ≤
      G.coupled.bounds.constant * Real.exp (-budget * Z.re) := by
    intro q hq
    rw [hjet q (G.request.derivatives_sublist word hword q hq)]
    exact Tr.estimate () q (G.request.derivatives_sublist word hword q hq) z
      ⟨hzfringe, hw, hreadyBounds⟩
  have hscaled := terminalExpMul_jet_norm_le (Fin.natAdd n lastFree) a hW hf word hxW hsub
  have hweightLe : weight word ≤ 1 + total := by
    have hs := Finset.single_le_sum (f := weight) (fun w _ => hweight w) hword
    exact hs.trans (by dsimp [total]; linarith)
  have hprefactor : weight word * G.coupled.bounds.constant ≤ constant :=
    mul_le_mul_of_nonneg_right hweightLe G.coupled.bounds.constant_positive.le
  have hdecay : Real.exp (a * Z.re) * Real.exp (-budget * Z.re) ≤
      Real.exp (-precision * G.test.path.joinCost p z.re) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hneg := mul_le_mul_of_nonpos_left hRe (show a - budget ≤ 0 by linarith [hab])
    dsimp [precision]
    nlinarith [hneg]
  calc
    _ ≤ weight word * (G.coupled.bounds.constant * Real.exp (-budget * Z.re)) *
        Real.exp (a * Z.re) := by simpa only [hcoord] using hscaled
    _ = (weight word * G.coupled.bounds.constant) *
        (Real.exp (a * Z.re) * Real.exp (-budget * Z.re)) := by ring
    _ ≤ constant * (Real.exp (a * Z.re) * Real.exp (-budget * Z.re)) :=
      mul_le_mul_of_nonneg_right hprefactor (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ ≤ constant * Real.exp (-precision * G.test.path.joinCost p z.re) :=
      mul_le_mul_of_nonneg_left hdecay hconstant.le

end Hilbert16.PackageProofs.TerminalIsolation
