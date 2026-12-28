import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldTransitions
/-! # The rate of a band from its backgrounds

The logarithm of a node of the flag is a finite combination of later scales and its background, and the scale of a free
node is a coordinate. So the derivatives of the scales of a band are polynomials in the scales and in the derivatives of
the backgrounds. When the sizes of the scales and the derivatives of the backgrounds have order zero in the current
scale, so have all derivatives of the scales, with a finite form for a fixed number of derivatives.
Source: `02-flags.tex:33–71`; `04-calculus.tex:95–109,356–390`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open scoped Topology

section Orders

variable {I : Type*} {d : ℕ} {H : Filter I} {Λ : I → ℝ} {X : I → ComplexSpace d}

/-- The exponential of a function has order zero when its value has, and the derivatives of the function have. -/
theorem JetOrder.exp_of_log (large : Tendsto Λ H atTop) {L : I → ComplexSpace d → ℂ} {N : ℕ}
    (smooth : ∀ᶠ i in H, SmoothAt (L i) (X i)) (value : ∀ M < 0, ∀ᶠ i in H, ‖Complex.exp (L i (X i))‖ ≤ Real.exp (-M * Λ i))
    (slots : ∀ s, ∀ N' < N, JetOrder H Λ X N' 0 fun i => slotD s (L i)) :
    JetOrder H Λ X N 0 fun i y => Complex.exp (L i y) := by
  have base : JetOrder H Λ X 0 0 fun i y => Complex.exp (L i y) := .base (smooth.mono fun i h => h.cexp) value
  induction N with
  | zero => exact base
  | succ N ih =>
    refine .step base fun s => ?_
    have prod := (slots s N (Nat.lt_succ_self N)).mul large (ih fun s N' lt => slots s N' (Nat.lt_succ_of_lt lt))
    rw [add_zero] at prod
    refine prod.congr (smooth.mono fun i h => ?_)
    exact (slotD_exp h s).symm

theorem JetOrder.coordinate (large : Tendsto Λ H atTop) (c : Fin d) (N : ℕ)
    (value : ∀ M < 0, ∀ᶠ i in H, ‖X i c‖ ≤ Real.exp (-M * Λ i)) : JetOrder H Λ X N 0 fun _ y => y c := by
  have smooth (x : ComplexSpace d) : SmoothAt (fun y : ComplexSpace d => y c) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) c).contDiff.contDiffAt)
  have base : JetOrder H Λ X 0 0 fun _ y => y c := .base (Eventually.of_forall fun i => smooth _) value
  cases N with
  | zero => exact base
  | succ N =>
    refine .step base fun s => ?_
    have const : slotD s (fun y : ComplexSpace d => y c) = fun _ => (Pi.single s.1 (if s.2 then Complex.I else 1) : ComplexSpace d) c := by
      funext y
      exact congrArg (fun D : ComplexSpace d →L[ℝ] ℂ => D (Pi.single s.1 (if s.2 then Complex.I else 1)))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) c).fderiv
    rw [const]
    exact .bounded large N (Eventually.of_forall fun _ => le_rfl)

end Orders

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The scales of a band have order zero with their derivatives when their sizes and the derivatives of the backgrounds
have. Source: `04-calculus.tex:95–109`. -/
theorem scales_order {I : Type*} {H : Filter I} {Λ : I → ℝ} {X : I → ComplexSpace (n + k)} (large : Tendsto Λ H atTop) (N : ℕ)
    {j : Fin m} {L B : Fin m → I → ComplexSpace (n + k) → ℂ} (smooth : ∀ l, ∀ᶠ i in H, SmoothAt (L l i) (X i))
    (free : ∀ l : Fin k, ∀ᶠ i in H, ∀ᶠ y in 𝓝 (X i), Complex.exp (L (F.freeNode l) i y) = y (Fin.natAdd n l))
    (dependent : ∀ l, l ∉ range F.freeNode → ∀ᶠ i in H, ∀ᶠ y in 𝓝 (X i),
      L l i y = ∑ l', (F.coefficient l l' : ℂ) * Complex.exp (L l' i y) + B l i y)
    (value : ∀ l, j ≤ l → ∀ M < 0, ∀ᶠ i in H, ‖Complex.exp (L l i (X i))‖ ≤ Real.exp (-M * Λ i))
    (background : ∀ l, j ≤ l → JetOrder H Λ X N 0 (B l)) (l : Fin m) (hl : j ≤ l) :
    JetOrder H Λ X N 0 fun i y => Complex.exp (L l i y) := by
  induction h : m - l.val using Nat.strong_induction_on generalizing l with
  | _ r ih =>
    by_cases hf : l ∈ range F.freeNode
    · obtain ⟨a, rfl⟩ := hf
      refine (JetOrder.coordinate large (Fin.natAdd n a) N fun M lt => ?_).congr
        ((free a).mono fun i hi => hi.mono fun y hy => hy.symm)
      filter_upwards [value _ hl M lt, free a] with i h1 h2
      rw [← h2.self_of_nhds]
      exact h1
    · refine JetOrder.exp_of_log large (smooth l) (value l hl) fun s N' lt => ?_
      have later : JetOrder H Λ X N 0 fun i y => ∑ l', (F.coefficient l l' : ℂ) * Complex.exp (L l' i y) + B l i y := by
        have sum : JetOrder H Λ X N 0 (∑ l', fun i y => (F.coefficient l l' : ℂ) * Complex.exp (L l' i y)) := by
          refine JetOrder.sum large _ fun l' _ => ?_
          by_cases c0 : F.coefficient l l' = 0
          · refine (JetOrder.zero N 0).congr (Eventually.of_forall fun i => Eventually.of_forall fun y => ?_)
            simp [c0]
          · have lt' : l < l' := not_le.mp fun le => c0 (F.triangular l l' le)
            exact (ih (m - l'.val) (by have := l'.isLt; have : l.val < l'.val := lt'; omega) l' (hl.trans lt'.le) rfl).smul large _
        refine (sum.add large (background l hl)).congr (Eventually.of_forall fun i => Eventually.of_forall fun y => ?_)
        simp only [Pi.add_apply, Finset.sum_apply]
      have near : JetOrder H Λ X N 0 (L l) := later.congr ((dependent l hf).mono fun i hi => hi.mono fun y hy => hy.symm)
      exact (near.lower (Nat.succ_le_of_lt lt)).slot s

/-- A property along a decreasing sequence of conditions is paid by one of them. -/
theorem eventually_antitone {I : Type*} {C : ℕ → Set I} (anti : Antitone C) {φ : I → Prop} (h : ∀ᶠ i in ⨅ r, 𝓟 (C r), φ i) :
    ∃ r, ∀ i ∈ C r, φ i := by
  obtain ⟨r, _, hr⟩ := (hasBasis_iInf_principal (directed_of_isDirected_le fun _ _ le => anti le)).mem_iff.mp h
  exact ⟨r, fun i hi => hr hi⟩

/-- For every number of derivatives and every positive power there are one power and one distance: at a point of one
determination where the scales and the derivatives of the backgrounds of a band have at most this power, the derivatives of
the rate have at most the given one. Source: `02-flags.tex:33–71`; `04-calculus.tex:95–109`. -/
theorem rate_payment (C : PacketCore Tag F n b) (sign : Bool) (j : Fin m) (N : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > 0, ∃ far : ℝ, ∀ (t : Tag) (x : ComplexSpace (n + k)) (scale : ℝ)
      (L : ∀ l, RepresentativeAt (C.logarithm sign j l) t x) (B : ∀ l, RepresentativeAt (C.background sign j l) t x), far ≤ scale →
      (∀ l, j ≤ l → ‖Complex.exp (L l).value‖ ≤ Real.exp (δ * scale)) →
      (∀ l, j ≤ l → ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        ‖complexIndependentJet w ((C.background sign j l).value (B l).representative) x‖ ≤ Real.exp (δ * scale)) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        Small (fun y => Complex.exp ((C.logarithm sign j j).value (L j).representative y)) x w (-ε) scale := by
  let I := Σ (t : Tag) (x : ComplexSpace (n + k)) (_ : ℝ),
    (∀ l, RepresentativeAt (C.logarithm sign j l) t x) × ∀ l, RepresentativeAt (C.background sign j l) t x
  let X : I → ComplexSpace (n + k) := fun i => i.2.1
  let Λ : I → ℝ := fun i => i.2.2.1
  let L (l : Fin m) (i : I) : ComplexSpace (n + k) → ℂ := (C.logarithm sign j l).value (i.2.2.2.1 l).representative
  let B (l : Fin m) (i : I) : ComplexSpace (n + k) → ℂ := (C.background sign j l).value (i.2.2.2.2 l).representative
  let Q (r : ℕ) : Set I := {i | (r : ℝ) ≤ Λ i ∧ (∀ l, j ≤ l → ‖Complex.exp (L l i (X i))‖ ≤ Real.exp (1 / ((r : ℝ) + 1) * Λ i)) ∧
    ∀ l, j ≤ l → ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
      ‖complexIndependentJet w (B l i) (X i)‖ ≤ Real.exp (1 / ((r : ℝ) + 1) * Λ i)}
  have mono {r r' : ℕ} (le : r ≤ r') {i : I} (h : (r' : ℝ) ≤ Λ i) :
      Real.exp (1 / ((r' : ℝ) + 1) * Λ i) ≤ Real.exp (1 / ((r : ℝ) + 1) * Λ i) := by
    have : (0 : ℝ) ≤ Λ i := (Nat.cast_nonneg r').trans h
    have : (r : ℝ) ≤ r' := by exact_mod_cast le
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le ?_ ?_) (by assumption))
    · positivity
    · linarith
  have anti : Antitone Q := fun r r' le i hi => ⟨(show (r : ℝ) ≤ r' by exact_mod_cast le).trans hi.1,
    fun l hl => (hi.2.1 l hl).trans (mono le hi.1), fun l hl w hw => (hi.2.2 l hl w hw).trans (mono le hi.1)⟩
  let H : Filter I := ⨅ r, 𝓟 (Q r)
  have ev (r : ℕ) : ∀ᶠ i in H, i ∈ Q r := mem_iInf_of_mem r (mem_principal_self _)
  have large : Tendsto Λ H atTop := tendsto_atTop.mpr fun M => by
    obtain ⟨r, hr⟩ := exists_nat_ge M
    exact (ev r).mono fun i hi => hr.trans hi.1
  have power {M : ℝ} (neg : M < 0) : ∃ r : ℕ, ∀ i ∈ Q r, Real.exp (1 / ((r : ℝ) + 1) * Λ i) ≤ Real.exp (-M * Λ i) := by
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt (neg_pos.mpr neg)
    exact ⟨r, fun i hi => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr.le ((Nat.cast_nonneg r).trans hi.1))⟩
  have smoothL (l : Fin m) (i : I) : SmoothAt (L l i) (X i) :=
    ((C.logarithm sign j l).smooth _).contDiffAt (((C.logarithm sign j l).domain_open _).mem_nhds (i.2.2.2.1 l).contains)
  have smoothB (l : Fin m) (i : I) : SmoothAt (B l i) (X i) :=
    ((C.background sign j l).smooth _).contDiffAt (((C.background sign j l).domain_open _).mem_nhds (i.2.2.2.2 l).contains)
  have identity (i : I) : ∀ᶠ y in 𝓝 (X i), (∀ l : Fin k, Complex.exp (L (F.freeNode l) i y) = y (Fin.natAdd n l)) ∧
      ∀ l, l ∉ range F.freeNode → L l i y = ∑ l', (F.coefficient l l' : ℂ) * Complex.exp (L l' i y) + B l i y := by
    have h1 : ∀ᶠ y in 𝓝 (X i), ∀ l, y ∈ (C.logarithm sign j l).domain (i.2.2.2.1 l).representative :=
      eventually_all.mpr fun l => ((C.logarithm sign j l).domain_open _).mem_nhds (i.2.2.2.1 l).contains
    have h2 : ∀ᶠ y in 𝓝 (X i), ∀ l, y ∈ (C.background sign j l).domain (i.2.2.2.2 l).representative :=
      eventually_all.mpr fun l => ((C.background sign j l).domain_open _).mem_nhds (i.2.2.2.2 l).contains
    filter_upwards [h1, h2] with y y1 y2
    exact C.flag_identity sign j i.1 y (fun l => ⟨(i.2.2.2.1 l).representative, y1 l, (i.2.2.2.1 l).same_lift⟩)
      fun l => ⟨(i.2.2.2.2 l).representative, y2 l, (i.2.2.2.2 l).same_lift⟩
  have order := scales_order (F := F) large N (j := j) (L := L) (B := B) (fun l => Eventually.of_forall (smoothL l))
    (fun l => Eventually.of_forall fun i => (identity i).mono fun y h => h.1 l)
    (fun l hl => Eventually.of_forall fun i => (identity i).mono fun y h => h.2 l hl)
    (fun l hl M neg => by
      obtain ⟨r, hr⟩ := power neg
      exact (ev r).mono fun i hi => (hi.2.1 l hl).trans (hr i hi))
    (fun l hl => ⟨Eventually.of_forall (smoothB l), fun w hw M neg => by
      obtain ⟨r, hr⟩ := power neg
      exact (ev r).mono fun i hi => (hi.2.2 l hl w hw).trans (hr i hi)⟩) j le_rfl
  obtain ⟨r, hr⟩ := eventually_antitone anti (order.small (neg_lt_zero.mpr pos))
  exact ⟨1 / ((r : ℝ) + 1), by positivity, r, fun t x scale L' B' far size jets w hw =>
    hr ⟨t, x, scale, L', B'⟩ ⟨far, size, jets⟩ w hw⟩

#print axioms scales_order
#print axioms rate_payment

end Hilbert16.CleanRoom.Series
