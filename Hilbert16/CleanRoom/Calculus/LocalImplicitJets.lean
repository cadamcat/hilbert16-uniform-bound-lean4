import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ImplicitRoots.ComplexGraph
import Hilbert16.ImplicitRoots.ComplexJets
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.ImplicitBounds
import Hilbert16.ImplicitRoots.SeamBounds
/-! # Derivatives of an implicit function at one point

The equations of an implicit function are known at one point only: their jets there, the inverse of the limiting
Jacobian, and the size of their jets in marked directions. By continuity they hold with slightly larger constants
nearby, so the bounds for implicit graphs apply at the point. Two implicit functions of nearly equal equations have
nearly equal jets.
Source: `04-calculus.tex:825–869,889–961,971–996`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped Topology

variable {p q d r : ℕ}

theorem _root_.ContDiffAt.exists_openSet {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E → G} {x : E} (h : ContDiffAt ℝ r f x) : ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ r f O := by
  obtain ⟨O, sub, openO, hit⟩ := _root_.mem_nhds_iff.mp (h.eventually (by simp))
  exact ⟨O, openO, hit, fun w hw => (show ContDiffAt ℝ r f w from sub hw).contDiffWithinAt⟩

/-- An implicit function with its equation at one point.
Source: `04-calculus.tex:825–869,889–925`. -/
structure PointEquation (A : ComplexSpace p →L[ℝ] ComplexSpace d) (B : ComplexSpace q →L[ℝ] ComplexSpace d)
    (f : ComplexSpace d → ComplexSpace q) (v : ComplexSpace p → ComplexSpace q) (y : ComplexSpace p) (r : ℕ) (M K : ℝ) :
    Prop where
  source : ‖A‖ ≤ 1
  unknown : ‖B‖ ≤ 1
  smooth : ContDiffAt ℝ r f (A y + B (v y))
  sheet : ContDiffAt ℝ r v y
  zero : ∀ᶠ y' in 𝓝 y, f (A y' + B (v y')) = 0
  margin : ∃ L : ComplexSpace q ≃L[ℝ] ComplexSpace q, ‖L.symm.toContinuousLinearMap‖ ≤ K ∧
    ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - L.symm.toContinuousLinearMap.comp ((fderiv ℝ f (A y + B (v y))).comp B)‖ < 1 / 2
  jets : ∀ word : List (ComplexDerivativeSlot d), 1 ≤ word.length → word.length ≤ r →
    ‖complexVectorJet word f (A y + B (v y))‖ ≤ M

/-- The factor between the jets of words and the full derivatives. -/
def frameFactor (d r : ℕ) : ℝ := ((Fintype.card (ComplexDerivativeSlot d) : ℝ) + 1) ^ r

theorem frameFactor_positive (d r : ℕ) : 0 < frameFactor d r := by unfold frameFactor; positivity

theorem card_pow_le_frameFactor {j : ℕ} (hj : j ≤ r) :
    (Fintype.card (ComplexDerivativeSlot d) : ℝ) ^ j ≤ frameFactor d r := pow_length_le hj (by positivity)

variable {A : ComplexSpace p →L[ℝ] ComplexSpace d} {B : ComplexSpace q →L[ℝ] ComplexSpace d}
  {f : ComplexSpace d → ComplexSpace q} {v : ComplexSpace p → ComplexSpace q} {y : ComplexSpace p} {M K : ℝ}

/-- The full derivatives from the jets of words. -/
theorem iteratedFDeriv_le_of_words {g : ComplexSpace d → ComplexSpace q} {x : ComplexSpace d} (smooth : ContDiffAt ℝ r g x)
    (M0 : 0 ≤ M) {j : ℕ} (low : j ≤ r) (words : ∀ t : Fin j → ComplexDerivativeSlot d, ‖complexVectorJet (List.ofFn t) g x‖ ≤ M) :
    ‖iteratedFDeriv ℝ j g x‖ ≤ frameFactor d r * M := by
  classical
  obtain ⟨O, openO, hit, on⟩ := smooth.exists_openSet
  refine ((complexFrame d).norm_le _ M0 fun t => ?_).trans (mul_le_mul_of_nonneg_right (card_pow_le_frameFactor low) M0)
  rw [← complexVectorJet_ofFn openO on t low hit]
  exact words t

/-- The implicit graph of a point equation on a small neighbourhood of the point.
Source: `04-calculus.tex:825–869,889–925`. -/
theorem PointEquation.graph (H : PointEquation A B f v y r M K) (r1 : 1 ≤ r) (M0 : 0 ≤ M)
    {near : Set (ComplexSpace d)} (hnear : near ∈ 𝓝 (A y + B (v y))) :
    ∃ G : ImplicitGraph (ComplexSpace p) (ComplexSpace q) (ComplexSpace d), G.A = A ∧ G.B = B ∧ G.v = v ∧ G.F = f ∧
      G.order = r ∧ y ∈ G.U ∧ (∀ y' ∈ G.U, ‖(G.jacobian y').symm.toContinuousLinearMap‖ ≤ 2 * K) ∧
      (∀ y' ∈ G.U, G.point y' ∈ near) ∧
      ∀ y' ∈ G.U, ∀ j, 1 ≤ j → j ≤ G.order → ‖iteratedFDeriv ℝ j G.F (G.point y')‖ ≤ frameFactor d r * M + 1 := by
  classical
  obtain ⟨L, small, margin⟩ := H.margin
  let pt := A y + B (v y)
  let gap (w : ComplexSpace d) : ℝ :=
    ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - L.symm.toContinuousLinearMap.comp ((fderiv ℝ f w).comp B)‖
  have continuousD : ContinuousAt (fun w => fderiv ℝ f w) pt :=
    H.smooth.continuousAt_fderiv (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp r1))
  have continuousGap : ContinuousAt gap pt := by
    have h : ContinuousAt (fun w => (fderiv ℝ f w).comp B) pt := continuousD.clm_comp continuousAt_const
    exact (continuousAt_const.sub (continuousAt_const.clm_comp h)).norm
  have jetNear (j : Fin (r + 1)) (pos : 1 ≤ j.val) : ∀ᶠ w in 𝓝 pt, ‖iteratedFDeriv ℝ j.val f w‖ < frameFactor d r * M + 1 := by
    have low : j.val ≤ r := Nat.lt_succ_iff.mp j.isLt
    have h := (H.smooth.continuousAt_iteratedFDeriv (k := j.val) (by exact_mod_cast low)).norm
    refine h.eventually (gt_mem_nhds ?_)
    have paid := iteratedFDeriv_le_of_words H.smooth M0 low fun t =>
      H.jets (List.ofFn t) (by simpa using pos) (by simpa using low)
    exact paid.trans_lt (lt_add_one _)
  have good : ∀ᶠ w in 𝓝 pt, ContDiffAt ℝ r f w ∧ gap w < 1 / 2 ∧ w ∈ near ∧
      ∀ j : Fin (r + 1), 1 ≤ j.val → ‖iteratedFDeriv ℝ j.val f w‖ < frameFactor d r * M + 1 := by
    refine (H.smooth.eventually (by simp)).and ((continuousGap.eventually (gt_mem_nhds margin)).and ((show ∀ᶠ w in 𝓝 pt, w ∈ near from hnear).and ?_))
    refine eventually_all.mpr fun j => ?_
    by_cases pos : 1 ≤ j.val
    · exact (jetNear j pos).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (pos h).elim
  obtain ⟨V, inV, openV, hitV⟩ := _root_.mem_nhds_iff.mp good
  have moves : ContinuousAt (fun y' => A y' + B (v y')) y :=
    A.continuous.continuousAt.add (B.continuous.continuousAt.comp H.sheet.continuousAt)
  have goodSource : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ r v y' ∧ f (A y' + B (v y')) = 0 ∧ A y' + B (v y') ∈ V :=
    (H.sheet.eventually (by simp)).and (H.zero.and (moves.eventually (openV.mem_nhds hitV)))
  obtain ⟨U, inU, openU, hitU⟩ := _root_.mem_nhds_iff.mp goodSource
  have jac (y' : ComplexSpace p) (hy : y' ∈ U) := near_identity_equiv L ((fderiv ℝ f (A y' + B (v y'))).comp B)
    (inV (inU hy).2.2).2.1.le
  let jacobian (y' : ComplexSpace p) : ComplexSpace q ≃L[ℝ] ComplexSpace q :=
    if hy : y' ∈ U then (jac y' hy).choose else L
  refine ⟨{
    A := A
    B := B
    v := v
    F := f
    U := U
    V := V
    order := r
    U_open := openU
    V_open := openV
    F_smooth := fun w hw => (inV hw).1.contDiffWithinAt
    v_smooth := fun y' hy => (inU hy).1.contDiffWithinAt
    maps := fun y' hy => (inU hy).2.2
    zero := fun y' hy => (inU hy).2.1
    jacobian := jacobian
    jacobian_eq := fun y' hy => by
      simp only [jacobian, dif_pos hy]
      exact (jac y' hy).choose_spec.1.symm }, rfl, rfl, rfl, rfl, rfl, hitU, fun y' hy => ?_, fun y' hy => ?_, fun y' hy j pos low => ?_⟩
  · simp only [jacobian, dif_pos hy]
    exact (jac y' hy).choose_spec.2.trans (by gcongr)
  · exact (inV (inU hy).2.2).2.2.1
  · exact ((inV (inU hy).2.2).2.2.2 ⟨j, Nat.lt_succ_of_le low⟩ pos).le

/-- The jets of an implicit function at a point, with their size in marked directions.
Source: `04-calculus.tex:948–961`. -/
theorem exists_pointJets (p q d r : ℕ) (r1 : 1 ≤ r) {M K : ℝ} (M0 : 0 ≤ M) (K0 : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ComplexSpace p →L[ℝ] ComplexSpace d) (B : ComplexSpace q →L[ℝ] ComplexSpace d)
      (f : ComplexSpace d → ComplexSpace q) (v : ComplexSpace p → ComplexSpace q) (y : ComplexSpace p),
      PointEquation A B f v y r M K →
      (∀ j, 1 ≤ j → j ≤ r → ‖iteratedFDeriv ℝ j v y‖ ≤ C) ∧
      (∀ word : List (ComplexDerivativeSlot p), 1 ≤ word.length → word.length ≤ r → ‖complexVectorJet word v y‖ ≤ C) ∧
      ∀ (marked : Set (ComplexDerivativeSlot p)) (marked' : Set (ComplexDerivativeSlot d)) (σ : ℝ), 0 < σ →
        (∀ e, (∀ s ∉ marked, (complexFrame p).coord s e = 0) → ∀ s ∉ marked', (complexFrame d).coord s (A e) = 0) →
        (∀ word : List (ComplexDerivativeSlot d), 1 ≤ word.length → word.length ≤ r → (∃ slot ∈ word, slot ∈ marked') →
          ‖complexVectorJet word f (A y + B (v y))‖ ≤ σ) →
        ∀ word : List (ComplexDerivativeSlot p), word.length ≤ r → (∃ slot ∈ word, slot ∈ marked) →
          ‖complexVectorJet word v y‖ ≤ C * σ := by
  classical
  let Q := frameFactor d r
  have Q0 : 0 < Q := frameFactor_positive d r
  let M₁ := Q * M + 1
  have M₁0 : 0 ≤ M₁ := by positivity
  have K₁0 : 0 ≤ 2 * K := by positivity
  let C₁ := boundSeq M₁ (2 * K) 1 1 r
  let C₂ := markSeq M₁ (2 * K) 1 1 (2 * Q) r
  have C₁0 : 0 ≤ C₁ := boundSeq_nonneg _ _ _ _ _
  have C₂0 : 0 ≤ C₂ := markSeq_nonneg _ _ _ _ _ _
  refine ⟨max C₁ C₂ + 1, by positivity, fun A B f v y H => ?_⟩
  obtain ⟨O, openO, hitO, onO⟩ := H.sheet.exists_openSet
  have bounds (j : ℕ) (pos : 1 ≤ j) (low : j ≤ r) : ‖iteratedFDeriv ℝ j v y‖ ≤ max C₁ C₂ + 1 := by
    obtain ⟨G, eA, eB, ev, eF, eo, hit, inverse, _, jets⟩ := H.graph r1 M0 univ_mem
    have h := G.bounded M₁0 K₁0 (eA ▸ H.source) (eB ▸ H.unknown) inverse jets j pos (eo ▸ low) y hit
    rw [ev] at h
    refine h.trans ((boundSeq_mono _ _ _ _ low).trans ?_)
    linarith [le_max_left C₁ C₂]
  refine ⟨bounds, fun word pos low => ?_, fun marked marked' σ σ0 carry small word low hit => ?_⟩
  · refine (norm_complexVectorJet_le openO onO word low hitO).trans ?_
    exact bounds _ (by simpa using pos) (by simpa using low)
  · -- the marked jets stay small near the point
    let near : Set (ComplexSpace d) := {w | ∀ (j : Fin (r + 1)) (t : Fin j.val → ComplexDerivativeSlot d), 1 ≤ j.val →
      (∃ k, t k ∈ marked') → ‖iteratedFDeriv ℝ j.val f w (fun k => (complexFrame d).vec (t k))‖ < 2 * σ}
    obtain ⟨O', openO', hitO', onO'⟩ := H.smooth.exists_openSet
    have hnear : near ∈ 𝓝 (A y + B (v y)) := by
      refine eventually_all.mpr fun j => eventually_all.mpr fun t => ?_
      by_cases use : 1 ≤ j.val ∧ ∃ k, t k ∈ marked'
      · obtain ⟨pos, k, hk⟩ := use
        have low' : j.val ≤ r := Nat.lt_succ_iff.mp j.isLt
        have h := (H.smooth.continuousAt_iteratedFDeriv (k := j.val) (by exact_mod_cast low'))
        have h' : ContinuousAt (fun w => ‖iteratedFDeriv ℝ j.val f w (fun k => (complexFrame d).vec (t k))‖) (A y + B (v y)) :=
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j.val => ComplexSpace d) (ComplexSpace q)
            (fun k => (complexFrame d).vec (t k))).continuous.continuousAt.comp h).norm
        have value : ‖iteratedFDeriv ℝ j.val f (A y + B (v y)) (fun k => (complexFrame d).vec (t k))‖ ≤ σ := by
          rw [← complexVectorJet_ofFn openO' onO' t low' hitO']
          exact small _ (by simpa using pos) (by simpa using low') ⟨t k, List.mem_ofFn.mpr ⟨k, rfl⟩, hk⟩
        exact (h'.eventually (gt_mem_nhds (value.trans_lt (by linarith)))).mono fun _ h _ _ => h
      · exact Eventually.of_forall fun _ pos hk => (use ⟨pos, hk⟩).elim
    obtain ⟨G, eA, eB, ev, eF, eo, hitU, inverse, inside, jets⟩ := H.graph r1 M0 hnear
    obtain ⟨slot, member, chosen⟩ := hit
    obtain ⟨n₀, hn₀⟩ := List.mem_iff_get.mp member
    have len : (word.map (complexFrame p).vec).length = word.length := by simp
    let k₀ : Fin (word.map (complexFrame p).vec).length := Fin.cast len.symm n₀
    have at₀ : (word.map (complexFrame p).vec).get k₀ = (complexFrame p).vec slot := by
      simp only [k₀, List.get_eq_getElem, List.getElem_map, Fin.val_cast]
      rw [← hn₀]; rfl
    have marks := G.marked M₁0 K₁0 (eA ▸ H.source) (eB ▸ H.unknown) (Q := 2 * Q) (by positivity) inverse jets
      {e | ∀ s ∉ marked, (complexFrame p).coord s e = 0} {w | ∀ s ∉ marked', (complexFrame d).coord s w = 0}
      (fun e he => by rw [eA]; exact carry e he) (fun _ => σ) (fun _ _ => σ0.le) (fun y' hy j pos low' w k hw => by
        have h := (complexFrame d).norm_apply_le_marked (iteratedFDeriv ℝ j G.F (G.point y')) marked' (ε := 2 * σ)
          (by positivity) (fun t hk => by
            rw [eF]
            exact (inside y' hy ⟨j, Nat.lt_succ_of_le (eo ▸ low')⟩ t pos hk).le) w k hw
        refine h.trans ?_
        have power := card_pow_le_frameFactor (d := d) (eo ▸ low')
        calc
          _ ≤ Q * (2 * σ) * ∏ k, ‖w k‖ := by gcongr
          _ = 2 * Q * σ * ∏ k, ‖w k‖ := by ring)
      (word.map (complexFrame p).vec).length (by have := n₀.isLt; simp; omega) (by rw [eo]; simpa using low) y hitU
      (fun i => (word.map (complexFrame p).vec).get i) k₀ (by rw [at₀]; exact complexFrame_vec_marked chosen)
    rw [ev] at marks
    rw [complexVectorJet_eq_iteratedFDeriv openO onO word low hitO]
    refine marks.trans ?_
    have product : ∏ i, ‖(word.map (complexFrame p).vec).get i‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
        simp only [List.get_eq_getElem, List.getElem_map]
        exact norm_complexFrame_vec_le _
    have seq := markSeq_nonneg M₁ (2 * K) 1 1 (2 * Q) (word.map (complexFrame p).vec).length
    calc
      _ ≤ markSeq M₁ (2 * K) 1 1 (2 * Q) (word.map (complexFrame p).vec).length * σ * 1 := by gcongr
      _ ≤ (max C₁ C₂ + 1) * σ := by
        rw [mul_one]
        gcongr
        refine (markSeq_mono _ _ _ _ _ (show _ ≤ r by simpa using low)).trans ?_
        linarith [le_max_right C₁ C₂]

/-- Two implicit functions with nearly equal jets of their equations have nearly equal jets.
Source: `04-calculus.tex:971–996`. -/
theorem exists_pointSeam (p q d r : ℕ) (r1 : 1 ≤ r) {M K : ℝ} (M0 : 0 ≤ M) (K0 : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ComplexSpace p →L[ℝ] ComplexSpace d) (B : ComplexSpace q →L[ℝ] ComplexSpace d)
      (f₁ f₂ : ComplexSpace d → ComplexSpace q) (v₁ v₂ : ComplexSpace p → ComplexSpace q) (y : ComplexSpace p),
      PointEquation A B f₁ v₁ y r M K → PointEquation A B f₂ v₂ y r M K → ∀ ε : ℝ, 0 ≤ ε →
        (∀ word : List (ComplexDerivativeSlot d), 1 ≤ word.length → word.length ≤ r →
          ‖complexVectorJet word f₁ (A y + B (v₁ y)) - complexVectorJet word f₂ (A y + B (v₂ y))‖ ≤ ε) →
        ∀ word : List (ComplexDerivativeSlot p), 1 ≤ word.length → word.length ≤ r →
          ‖complexVectorJet word v₁ y - complexVectorJet word v₂ y‖ ≤ C * ε := by
  classical
  obtain ⟨β, β0, bounds⟩ := exists_pointJets p q d r r1 M0 K0
  let Q := frameFactor d r
  have Q0 : 0 < Q := frameFactor_positive d r
  let M₁ := Q * M + 1
  have M₁0 : 0 ≤ M₁ := by positivity
  let C₁ := seamSeq M₁ (2 * K) 1 1 Q β r
  have C₁0 : 0 ≤ C₁ := seamSeq_nonneg _ _ _ _ _ _ _
  refine ⟨C₁ + 1, by positivity, fun A B f₁ f₂ v₁ v₂ y H₁ H₂ ε ε0 close word pos low => ?_⟩
  obtain ⟨G₁, eA₁, eB₁, ev₁, eF₁, eo₁, hit₁, inverse₁, _, _⟩ := H₁.graph r1 M0 univ_mem
  obtain ⟨G₂, eA₂, eB₂, ev₂, eF₂, eo₂, hit₂, _, _, jets₂⟩ := H₂.graph r1 M0 univ_mem
  have pt₁ : G₁.point y = A y + B (v₁ y) := by rw [ImplicitGraph.point, eA₁, eB₁, ev₁]
  have pt₂ : G₂.point y = A y + B (v₂ y) := by rw [ImplicitGraph.point, eA₂, eB₂, ev₂]
  obtain ⟨O₁, openO₁, hitO₁, onO₁⟩ := H₁.smooth.exists_openSet
  obtain ⟨O₂, openO₂, hitO₂, onO₂⟩ := H₂.smooth.exists_openSet
  have seam := ImplicitGraph.seam G₁ G₂ (eA₂.trans eA₁.symm) (eB₂.trans eB₁.symm) M₁0 (show 0 ≤ 2 * K by positivity)
    (eA₁ ▸ H₁.source) (eB₁ ▸ H₁.unknown) (Eb := Q) Q0.le β0.le ε0 hit₁ hit₂ eo₁.ge eo₂.ge (inverse₁ y hit₁)
    (fun j pos low => jets₂ y hit₂ j pos (eo₂ ▸ low)) (fun j pos low => by
      rw [eF₁, eF₂, pt₁, pt₂]
      refine ((complexFrame d).norm_le _ ε0 fun t => ?_).trans
        (mul_le_mul_of_nonneg_right (card_pow_le_frameFactor low) ε0)
      rw [ContinuousMultilinearMap.sub_apply, ← complexVectorJet_ofFn openO₁ onO₁ t low hitO₁,
        ← complexVectorJet_ofFn openO₂ onO₂ t low hitO₂]
      exact close _ (by simpa using pos) (by simpa using low))
    (fun j pos low => by rw [ev₁]; exact (bounds A B f₁ v₁ y H₁).1 j pos low)
    (fun j pos low => by rw [ev₂]; exact (bounds A B f₂ v₂ y H₂).1 j pos low)
    (word.map (complexFrame p).vec).length (by simpa using pos) (by simpa using low)
  rw [ev₁, ev₂] at seam
  obtain ⟨U₁, openU₁, hitU₁, onU₁⟩ := H₁.sheet.exists_openSet
  obtain ⟨U₂, openU₂, hitU₂, onU₂⟩ := H₂.sheet.exists_openSet
  rw [complexVectorJet_eq_iteratedFDeriv openU₁ onU₁ word low hitU₁,
    complexVectorJet_eq_iteratedFDeriv openU₂ onU₂ word low hitU₂, ← ContinuousMultilinearMap.sub_apply]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have product : ∏ i, ‖(word.map (complexFrame p).vec).get i‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      simp only [List.get_eq_getElem, List.getElem_map]
      exact norm_complexFrame_vec_le _
  calc
    _ ≤ (seamSeq M₁ (2 * K) 1 1 Q β (word.map (complexFrame p).vec).length * ε) * 1 :=
      mul_le_mul seam product (by positivity) (mul_nonneg (seamSeq_nonneg _ _ _ _ _ _ _) ε0)
    _ ≤ (C₁ + 1) * ε := by
      rw [mul_one]
      gcongr
      exact (seamSeq_mono _ _ _ _ _ _ (show _ ≤ r by simpa using low)).trans (le_add_of_nonneg_right zero_le_one)

/-- Two implicit functions are compared at the point of the first one: if the equations have nearly equal jets
there, and the second equations are regular on a convex set of the unknown which contains both points, then all jets
of the two functions are nearly equal, their values included.
Source: `04-calculus.tex:889–925,971–996`. -/
theorem exists_fieldSeam (p q d r : ℕ) (r1 : 1 ≤ r) {M K : ℝ} (M0 : 0 ≤ M) (K0 : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ComplexSpace p →L[ℝ] ComplexSpace d) (B : ComplexSpace q →L[ℝ] ComplexSpace d)
      (f₁ f₂ : ComplexSpace d → ComplexSpace q) (v₁ v₂ : ComplexSpace p → ComplexSpace q) (y : ComplexSpace p)
      (L : ComplexSpace q ≃L[ℝ] ComplexSpace q) (S : Set (ComplexSpace q)),
      PointEquation A B f₁ v₁ y r M K → PointEquation A B f₂ v₂ y r M K → ‖L.symm.toContinuousLinearMap‖ ≤ K →
      Convex ℝ S → v₁ y ∈ S → v₂ y ∈ S →
      (∀ x ∈ S, ContDiffAt ℝ (r + 1 : ℕ) f₂ (A y + B x) ∧
        (∀ word : List (ComplexDerivativeSlot d), 1 ≤ word.length → word.length ≤ r + 1 →
          ‖complexVectorJet word f₂ (A y + B x)‖ ≤ M) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) -
          L.symm.toContinuousLinearMap.comp ((fderiv ℝ f₂ (A y + B x)).comp B)‖ ≤ 1 / 2) →
      ∀ ε : ℝ, 0 ≤ ε →
        (∀ word : List (ComplexDerivativeSlot d), word.length ≤ r →
          ‖complexVectorJet word f₁ (A y + B (v₁ y)) - complexVectorJet word f₂ (A y + B (v₁ y))‖ ≤ ε) →
        ∀ word : List (ComplexDerivativeSlot p), word.length ≤ r →
          ‖complexVectorJet word v₁ y - complexVectorJet word v₂ y‖ ≤ C * ε := by
  classical
  obtain ⟨C, C0, seam⟩ := exists_pointSeam p q d r r1 M0 K0
  let Q := frameFactor d (r + 1) * M
  have Q0 : 0 ≤ Q := mul_nonneg (frameFactor_positive _ _).le M0
  let D := 1 + Q * (2 * K)
  have D0 : 0 < D := by positivity
  refine ⟨C * D + 2 * K, by positivity, fun A B f₁ f₂ v₁ v₂ y L S H₁ H₂ inverse convex in₁ in₂ regular ε ε0 close word short => ?_⟩
  let g (x : ComplexSpace q) : ComplexSpace d := A y + B x
  have inner (x : ComplexSpace q) : HasFDerivAt g B x := B.hasFDerivAt.const_add _
  -- the values
  have derivative (x : ComplexSpace q) (hx : x ∈ S) : HasFDerivAt (fun x => f₂ (g x)) ((fderiv ℝ f₂ (g x)).comp B) x :=
    (((regular x hx).1.differentiableAt (by simp)).hasFDerivAt).comp x (inner x)
  have near := near_identity_comparison (fun x => f₂ (g x)) L convex (fun x hx => (derivative x hx).differentiableAt)
    (fun x hx => by rw [(derivative x hx).fderiv]; exact (regular x hx).2.2) in₁ in₂
  have zero₁ : f₁ (g (v₁ y)) = 0 := H₁.zero.self_of_nhds
  have zero₂ : f₂ (g (v₂ y)) = 0 := H₂.zero.self_of_nhds
  have gap : ‖v₁ y - v₂ y‖ ≤ 2 * K * ε := by
    refine near.trans ?_
    have value : ‖f₂ (g (v₁ y)) - f₂ (g (v₂ y))‖ ≤ ε := by
      have h := close [] (Nat.zero_le _)
      change ‖f₁ (g (v₁ y)) - f₂ (g (v₁ y))‖ ≤ ε at h
      rw [zero₁, zero_sub, norm_neg] at h
      rwa [zero₂, sub_zero]
    calc
      _ ≤ 2 * (‖L.symm.toContinuousLinearMap‖ * ‖f₂ (g (v₁ y)) - f₂ (g (v₂ y))‖) := by
        gcongr
        exact L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ 2 * (K * ε) := by gcongr
      _ = _ := by ring
  rcases Nat.eq_zero_or_pos word.length with empty | pos
  · obtain rfl := List.length_eq_zero_iff.mp empty
    change ‖v₁ y - v₂ y‖ ≤ _
    refine gap.trans (mul_le_mul_of_nonneg_right ?_ ε0)
    exact le_add_of_nonneg_left (by positivity)
  · -- the jets of the second equations at the two points
    have shift (word : List (ComplexDerivativeSlot d)) (low : word.length ≤ r) :
        ‖complexVectorJet word f₂ (g (v₁ y)) - complexVectorJet word f₂ (g (v₂ y))‖ ≤ Q * (2 * K * ε) := by
      let j := (word.map (complexFrame d).vec).length
      have jr : j ≤ r := by simpa [j] using low
      have slope (x : ComplexSpace q) (hx : x ∈ S) :
          HasFDerivWithinAt (fun x => iteratedFDeriv ℝ j f₂ (g x))
            ((fderiv ℝ (iteratedFDeriv ℝ j f₂) (g x)).comp B) S x := by
        have h := (regular x hx).1.differentiableAt_iteratedFDeriv (m := j) (by exact_mod_cast Nat.lt_succ_of_le jr)
        exact (h.hasFDerivAt.comp x (inner x)).hasFDerivWithinAt
      have bound (x : ComplexSpace q) (hx : x ∈ S) : ‖(fderiv ℝ (iteratedFDeriv ℝ j f₂) (g x)).comp B‖ ≤ Q := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [norm_fderiv_iteratedFDeriv]
        have h := iteratedFDeriv_le_of_words (regular x hx).1 M0 (j := j + 1) (Nat.succ_le_succ jr) fun t =>
          (regular x hx).2.1 (List.ofFn t) (by simp) (by simpa using jr)
        calc
          _ ≤ Q * 1 := mul_le_mul h H₁.unknown (norm_nonneg _) Q0
          _ = Q := mul_one _
      have total := convex.norm_image_sub_le_of_norm_hasFDerivWithin_le slope bound in₂ in₁
      obtain ⟨O₁, open₁, hit₁, on₁⟩ := (regular _ in₁).1.exists_openSet
      obtain ⟨O₂, open₂, hit₂, on₂⟩ := (regular _ in₂).1.exists_openSet
      rw [complexVectorJet_eq_iteratedFDeriv open₁ on₁ word (low.trans (Nat.le_succ _)) hit₁,
        complexVectorJet_eq_iteratedFDeriv open₂ on₂ word (low.trans (Nat.le_succ _)) hit₂,
        ← ContinuousMultilinearMap.sub_apply]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      have product : ∏ i, ‖(word.map (complexFrame d).vec).get i‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
          simp only [List.get_eq_getElem, List.getElem_map]
          exact norm_complexFrame_vec_le _
      calc
        _ ≤ (Q * ‖v₁ y - v₂ y‖) * 1 := mul_le_mul total product (by positivity) (by positivity)
        _ ≤ Q * (2 * K * ε) := by rw [mul_one]; gcongr
    have all := seam A B f₁ f₂ v₁ v₂ y H₁ H₂ (D * ε) (by positivity) (fun word _ low => by
      have h := norm_add_le (complexVectorJet word f₁ (g (v₁ y)) - complexVectorJet word f₂ (g (v₁ y)))
        (complexVectorJet word f₂ (g (v₁ y)) - complexVectorJet word f₂ (g (v₂ y)))
      rw [sub_add_sub_cancel] at h
      refine h.trans ((add_le_add (close word low) (shift word low)).trans_eq ?_)
      dsimp only [D]
      ring) word pos short
    refine all.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ε0

#print axioms exists_pointJets
#print axioms exists_pointSeam
#print axioms exists_fieldSeam

end Hilbert16.CleanRoom
