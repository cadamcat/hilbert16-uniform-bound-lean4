import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveChildren
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.Retest.FormalArray
/-! # The kept children of the cleaned cuts

The cuts are chosen before the working request, so the finitely many children they keep fix one margin: every
strictly positive kept child is at least four margins, and every kept child above its budget is at least two margins
above it. A side weight large against the label growth of the kept children, at that margin, bounds every kept
nonnegative child of exponent `a` by `exp (-(a - 2η) Re Z_j)` on the owning fringe. This gives the extra kept children
of the cleaned transitions and the strictly positive children of the gaps.
Source: `03-separation.tex:132–172`; `04-calculus.tex:291–309,494–537,561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The margin of a family of cuts: a positive number below a quarter of every strictly positive kept child and below
half the excess of every kept child over its budget. Source: `04-calculus.tex:291–309,494–537`. -/
theorem exists_cut_margin {R' : PacketRequest m n k b} (cut : CleanupTruncations C R') :
    ∃ η : ℝ, 0 < η ∧ ∀ t (ht : t ∈ R'.transitions) (hzero : t.prefixValues = 0), ∀ a ∈ (cut t ht hzero).terms,
      (0 < a → 4 * η ≤ a) ∧ (t.budget < a → t.budget + 2 * η ≤ a) := by
  classical
  let gaps : {t // t ∈ R'.transitions.toFinset} → Finset ℝ := fun t =>
    if hzero : t.1.prefixValues = 0 then
      ((cut t.1 (List.mem_toFinset.mp t.2) hzero).terms.filter (fun a => 0 < a)).image (· / 4) ∪
        ((cut t.1 (List.mem_toFinset.mp t.2) hzero).terms.filter (fun a => t.1.budget < a)).image
          (fun a => (a - t.1.budget) / 2)
    else ∅
  let X : Finset ℝ := R'.transitions.toFinset.attach.biUnion gaps
  have positive : ∀ x ∈ X, 0 < x := by
    intro x hx
    obtain ⟨t, _, hx⟩ := Finset.mem_biUnion.mp hx
    simp only [gaps] at hx
    split_ifs at hx with hzero
    · rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have := (Finset.mem_filter.mp ha).2
        positivity
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have := (Finset.mem_filter.mp ha).2
        linarith
    · simp at hx
  have member : ∀ t (ht : t ∈ R'.transitions) (hzero : t.prefixValues = 0), gaps ⟨t, List.mem_toFinset.mpr ht⟩ ⊆ X :=
    fun t ht _ => Finset.subset_biUnion_of_mem gaps (Finset.mem_attach _ _)
  by_cases nonempty : X.Nonempty
  · refine ⟨X.min' nonempty, positive _ (X.min'_mem nonempty), fun t ht hzero a ha => ⟨fun pos => ?_, fun above => ?_⟩⟩
    · have mem : a / 4 ∈ X := member t ht hzero (by
        simp only [gaps, dif_pos hzero]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, pos⟩, rfl⟩))
      have := X.min'_le _ mem
      linarith
    · have mem : (a - t.budget) / 2 ∈ X := member t ht hzero (by
        simp only [gaps, dif_pos hzero]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, above⟩, rfl⟩))
      have := X.min'_le _ mem
      linarith
  · refine ⟨1, one_pos, fun t ht hzero a ha => ⟨fun pos => ?_, fun above => ?_⟩⟩
    · exact absurd ⟨a / 4, member t ht hzero (by
        simp only [gaps, dif_pos hzero]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, pos⟩, rfl⟩))⟩ nonempty
    · exact absurd ⟨(a - t.budget) / 2, member t ht hzero (by
        simp only [gaps, dif_pos hzero]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, above⟩, rfl⟩))⟩
        nonempty

variable {R R' : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- On a response, every kept nonnegative child of a finite family of truncations at zero-prefix transitions is bounded
on the owning fringe by `exp (-(a - 2η) Re Z_j)` at the forward targets of a common far threshold, once the side
weight is at least `2 (K + 1) / η` for the label growth `K` of the kept children below the last band, and the closed
larger box lies in the coefficient domains of the terminal ones.
Source: `03-separation.tex:132–172`; `04-calculus.tex:291–309,494–537`. -/
theorem keptChildren_bound (O : FlagPacketResponse A seed)
    (forward : ∃ H : RateThreshold m, CommonFar A H ∧ ResponseAtTargets O H)
    (ts : List (TransitionRequest m)) (terms : ∀ t ∈ ts, t.prefixValues = 0 → Finset ℝ)
    (fit : ∀ t ht hzero a, a ∈ terms t ht hzero → 0 ≤ a →
      let label := PacketLabel.child t.band t.prefixValues a
      ({sign := t.sign, label := label, backgroundNode := none, owner := t.band,
        region := .fringe} : PacketDomainUse m) ∈ R.domainUses ∧
      ∀ terminal : label.1 = Fin.last m,
        closure R.ordinary.larger ⊆ (C.coefficient t.sign (label.terminalExponent terminal)).domain)
    {L : PacketRequest m n k b} {K : ℝ} {HL : RateThreshold m}
    (growth : PacketLabelGrowthAt O.family O.evaluation L HL K)
    (growthReady : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i z, ForwardTarget A H i z → HL.Ready (A.test i).path z.re)
    {asked : PacketRequest m n k b} (wordsR : ∀ word ∈ asked.derivatives, word ∈ R.derivatives)
    (words : ∀ word ∈ asked.derivatives, word ∈ L.derivatives)
    (uses : ∀ t (ht : t ∈ ts) (hzero : t.prefixValues = 0), ∀ a ∈ terms t ht hzero, 0 ≤ a →
      t.band.val + 1 < m →
      (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
        L.domainUses)
    {η : ℝ} (hη : 0 < η) (side : 2 * (K + 1) / η ≤ R.minimumSideWeight) :
    ∃ (K' : ℝ) (H : RateThreshold m), 0 ≤ K' ∧ CommonFar A H ∧
      ∀ i t (ht : t ∈ ts) (hzero : t.prefixValues = 0), ∀ word ∈ asked.derivatives, ∀ z,
        z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe → ForwardTarget A H i z →
        ∀ a ∈ terms t ht hzero, 0 ≤ a →
          ‖transitionChildJet (O.evaluation i) t a word z‖ ≤ K' * Real.exp
            (-(a - 2 * η) * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  have forward' := forward
  obtain ⟨G, cG, readyG⟩ := forward'
  obtain ⟨H₀, c₀, ready, window⟩ := exists_response_window O cG readyG
  obtain ⟨B₁, H₁, _, c₁, inner⟩ := weightedChild_bound O forward growth growthReady wordsR words hη side
  obtain ⟨B₂, H₂, _, c₂, terminal⟩ := terminalWeightedChild_bound O forward hη wordsR
  choose Mt hMt₀ hMt using terminal
  let term (t : TransitionRequest m) (a : ℝ) : ℝ :=
    (∑ w ∈ asked.derivatives, childWeightFactor F t.band w a B₁ * Real.exp (max K 0)) +
      if h : (PacketLabel.child t.band t.prefixValues a).1 = Fin.last m then
        if hf : closure R.ordinary.larger ⊆
            (C.coefficient t.sign ((PacketLabel.child t.band t.prefixValues a).terminalExponent h)).domain then
          Mt t a h hf else 0
      else 0
  have term_nonneg (t : TransitionRequest m) (a : ℝ) : 0 ≤ term t a := by
    refine add_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (childWeightFactor_nonneg _ _ _ _ _) (Real.exp_nonneg _)) ?_
    split_ifs with h hf
    · exact hMt₀ t a h hf
    · exact le_rfl
    · exact le_rfl
  let total : ℝ := ∑ t ∈ ts.toFinset.attach,
    if hzero : t.1.prefixValues = 0 then
      ∑ a ∈ terms t.1 (List.mem_toFinset.mp t.2) hzero, term t.1 a else 0
  have total_nonneg : 0 ≤ total :=
    Finset.sum_nonneg fun t _ => by
      split_ifs
      · exact Finset.sum_nonneg fun a _ => term_nonneg _ _
      · exact le_rfl
  have term_le (t : TransitionRequest m) (ht : t ∈ ts) (hzero : t.prefixValues = 0) (a : ℝ)
      (ha : a ∈ terms t ht hzero) : term t a ≤ total := by
    have inner : term t a ≤ ∑ a ∈ terms t ht hzero, term t a :=
      Finset.single_le_sum (f := fun a => term t a) (fun a _ => term_nonneg t a) ha
    refine inner.trans ?_
    have mem : (⟨t, List.mem_toFinset.mpr ht⟩ : {x // x ∈ ts.toFinset}) ∈
        ts.toFinset.attach := Finset.mem_attach _ _
    refine le_trans ?_ (Finset.single_le_sum (f := fun x : {x // x ∈ ts.toFinset} =>
      if hzero : x.1.prefixValues = 0 then
        ∑ a ∈ terms x.1 (List.mem_toFinset.mp x.2) hzero, term x.1 a else 0)
      (fun x _ => by
        split_ifs
        · exact Finset.sum_nonneg fun a _ => term_nonneg _ _
        · exact le_rfl) mem)
    simp only [dite_eq_left_iff, hzero, not_true_eq_false, IsEmpty.forall_iff, dif_pos]
    exact le_rfl
  let far : RateThreshold m := ⟨H₀.comparisons ++ (H₁.comparisons ++ H₂.comparisons)⟩
  refine ⟨total, far, total_nonneg, c₀.append (c₁.append c₂), ?_⟩
  intro i t ht hzero word hword z fringe target a ha nonneg
  have room : z ∈ ((O.family.test i).geometry.room t.sign t.band).domain := fringe.1
  have scale_nonneg := packetTestScale_nonneg (O.family.test i) t.sign t.band z room
  set S := (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re with hS
  have fits := fit t ht hzero a ha nonneg
  by_cases next : t.band.val + 1 < m
  · have bound := inner i t a next (uses t ht hzero a ha nonneg next) word hword z fringe target.right.left
    have factor : childWeightFactor F t.band word a B₁ * Real.exp (max K 0) ≤ term t a := by
      refine le_trans ?_ (le_add_of_nonneg_right ?_)
      · exact Finset.single_le_sum (f := fun w => childWeightFactor F t.band w a B₁ * Real.exp (max K 0))
          (fun _ _ => mul_nonneg (childWeightFactor_nonneg _ _ _ _ _) (Real.exp_nonneg _)) hword
      · split_ifs with h hf
        · exact hMt₀ t a h hf
        · exact le_rfl
        · exact le_rfl
    exact bound.trans (mul_le_mul_of_nonneg_right (factor.trans (term_le t ht hzero a ha)) (Real.exp_nonneg _))
  · have last : (PacketLabel.child t.band t.prefixValues a).1 = Fin.last m := by
      apply Fin.ext
      simp only [PacketLabel.child, Fin.val_last]
      omega
    have hf := fits.2 last
    have domain : z ∈ (O.evaluation i).domain t.sign (PacketLabel.child t.band t.prefixValues a) :=
      (O.cover_of_window ready target.left (window i z target.left)).1 _ _
        (.inr ⟨_, fits.1, rfl, rfl, rfl, .inr (.inl ⟨rfl, rfl⟩), fringe⟩)
    have bound := hMt t a last hf i word hword z fringe target.right.right domain
    have value : Mt t a last hf ≤ term t a := by
      refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (childWeightFactor_nonneg _ _ _ _ _) (Real.exp_nonneg _)))
      simp only [dif_pos last, dif_pos hf]
      exact le_rfl
    have decay : Real.exp (-(a - η) * S) ≤ Real.exp (-(a - 2 * η) * S) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact bound.trans (mul_le_mul (value.trans (term_le t ht hzero a ha)) decay (Real.exp_nonneg _) total_nonneg)

#print axioms exists_cut_margin
#print axioms keptChildren_bound

end Hilbert16.CleanRoom
