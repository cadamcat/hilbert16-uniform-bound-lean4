import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexMarkedFieldBounds
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFieldBounds
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexTubeField
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexTubeFieldAppend
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexTubeSourceSlot
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.ImplicitRoots.ImplicitBounds
/-!
# Tube roots as implicit graphs in flattened coordinates

The source and unknown coordinates of a comparison tube equation are
flattened into one independent real space. Independent coordinate words then
compute iterated real derivatives on the real and imaginary unit frame.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set Filter Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint

variable {p q : ℕ}

theorem norm_fin_append_le {R : Type*} [NormedAddCommGroup R] {a b : ℕ} (u : Fin a → R)
    (w : Fin b → R) : ‖Fin.append u w‖ ≤ max ‖u‖ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; exact (norm_le_pi_norm u j).trans (le_max_left _ _)
  · simp only [Fin.append_right]; exact (norm_le_pi_norm w j).trans (le_max_right _ _)

/-- The source inclusion `y ↦ (y, 0)` in flattened complex coordinates. -/
def cSrc (p q : ℕ) : ComplexSpace p →L[ℝ] ComplexSpace (p + q) :=
  (appendL ℝ ℂ p q).comp (ContinuousLinearMap.inl ℝ _ _)

/-- The unknown inclusion `x ↦ (0, x)` in flattened complex coordinates. -/
def cUnk (p q : ℕ) : ComplexSpace q →L[ℝ] ComplexSpace (p + q) :=
  (appendL ℝ ℂ p q).comp (ContinuousLinearMap.inr ℝ _ _)

/-- Splitting flattened coordinates into source and unknown blocks. -/
def cSplit (p q : ℕ) : ComplexSpace (p + q) →L[ℝ] ComplexSpace p × ComplexSpace q :=
  (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd q j)).prod
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd p j))

@[simp] theorem cSrc_apply (y : ComplexSpace p) : cSrc p q y = Fin.append y 0 := by simp [cSrc]
@[simp] theorem cUnk_apply (x : ComplexSpace q) : cUnk p q x = Fin.append 0 x := by simp [cUnk]

theorem cSrc_add_cUnk (y : ComplexSpace p) (x : ComplexSpace q) :
    cSrc p q y + cUnk p q x = Fin.append y x := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

@[simp] theorem cSplit_append (y : ComplexSpace p) (x : ComplexSpace q) :
    cSplit p q (Fin.append y x) = (y, x) := by
  ext j <;> simp [cSplit]

theorem complexTubeField_eq (P : ComplexTubeEquation p q) :
    complexTubeField P = P.equation ∘ cSplit p q := rfl

theorem norm_cSrc_le : ‖cSrc p q‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [cSrc_apply, one_mul]
    exact (norm_fin_append_le _ _).trans (max_le le_rfl (by simp))

theorem norm_cUnk_le : ‖cUnk p q‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [cUnk_apply, one_mul]
    exact (norm_fin_append_le _ _).trans (max_le (by simp) le_rfl)

/-- The flattened tube. -/
def flatTube (P : ComplexTubeEquation p q) : Set (ComplexSpace (p + q)) := cSplit p q ⁻¹' P.tube

theorem flatTube_open (P : ComplexTubeEquation p q) : IsOpen (flatTube P) :=
  P.tube_open.preimage (cSplit p q).continuous

theorem append_mem_flatTube (P : ComplexTubeEquation p q) {y : ComplexSpace p}
    {x : ComplexSpace q} (h : (y, x) ∈ P.tube) : Fin.append y x ∈ flatTube P := by
  simpa [flatTube] using h

theorem complexTubeField_contDiffOn (P : ComplexTubeEquation p q) :
    ContDiffOn ℝ (⊤ : ℕ∞) (complexTubeField P) (flatTube P) := by
  rw [complexTubeField_eq]
  exact P.smooth.comp (cSplit p q).contDiff.contDiffOn (fun z hz => hz)

/-- Independent complex coordinate words are directional jets along the real frame. -/
theorem complexVectorJet_eq_dirJet {n : ℕ} {f : ComplexSpace n → ComplexSpace q}
    {O : Set (ComplexSpace n)} (hO : IsOpen O) {k : ℕ} (hf : ContDiffOn ℝ k f O) :
    ∀ word : List (ComplexDerivativeSlot n), word.length ≤ k → ∀ x ∈ O,
      complexVectorJet word f x = dirJet (word.map (complexFrame n).vec) f x
  | [], _, x, _ => rfl
  | s :: rest, hlen, x, hx => by
    have hlen' : rest.length < k := by simp at hlen; omega
    have hev : complexVectorJet rest f =ᶠ[𝓝 x] dirJet (rest.map (complexFrame n).vec) f := by
      filter_upwards [hO.mem_nhds hx] with z hz
      exact complexVectorJet_eq_dirJet hO hf rest hlen'.le z hz
    have hev2 : dirJet (rest.map (complexFrame n).vec) f =ᶠ[𝓝 x]
        fun z => iteratedFDeriv ℝ (rest.map (complexFrame n).vec).length f z
          (fun k => (rest.map (complexFrame n).vec).get k) := by
      filter_upwards [hO.mem_nhds hx] with z hz
      exact dirJet_eq_iteratedFDeriv hO hf _ (by simpa using hlen'.le) z hz
    have hdiff : DifferentiableAt ℝ (dirJet (rest.map (complexFrame n).vec) f) x := by
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev2
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (rest.map (complexFrame n).vec).length f) x :=
        (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt_iteratedFDeriv
          (by simpa using hlen')
      exact ((ContinuousMultilinearMap.apply ℝ _ _ _).hasFDerivAt.comp x hd.hasFDerivAt).differentiableAt
    obtain ⟨j₀, b⟩ := s
    funext j
    show fderiv ℝ (complexIndependentJet rest (fun z => f z j)) x
        (Pi.single j₀ (if b then Complex.I else 1)) =
      fderiv ℝ (dirJet (rest.map (complexFrame n).vec) f) x ((complexFrame n).vec (j₀, b)) j
    have hcomp : complexIndependentJet rest (fun z => f z j) =ᶠ[𝓝 x]
        fun z => dirJet (rest.map (complexFrame n).vec) f z j := by
      filter_upwards [hev] with z hz
      exact congrFun hz j
    rw [hcomp.fderiv_eq]
    have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℂ) j).hasFDerivAt).comp
      x hdiff.hasFDerivAt
    rw [show (fun z => dirJet (rest.map (complexFrame n).vec) f z j) =
      ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℂ) j) ∘
        dirJet (rest.map (complexFrame n).vec) f from rfl, hproj.fderiv]
    rfl

theorem complexVectorJet_ofFn {n : ℕ} {f : ComplexSpace n → ComplexSpace q}
    {O : Set (ComplexSpace n)} (hO : IsOpen O) {k : ℕ} (hf : ContDiffOn ℝ k f O) {j : ℕ}
    (t : Fin j → ComplexDerivativeSlot n) (hj : j ≤ k) {x : ComplexSpace n} (hx : x ∈ O) :
    complexVectorJet (List.ofFn t) f x =
      iteratedFDeriv ℝ j f x (fun i => (complexFrame n).vec (t i)) := by
  rw [complexVectorJet_eq_dirJet hO hf _ (by simpa using hj) x hx]
  exact dirJet_ofFn hO hf _ t hj hx

theorem norm_complexFrame_vec_le {n : ℕ} (s : ComplexDerivativeSlot n) :
    ‖(complexFrame n).vec s‖ ≤ 1 := by
  rcases s with ⟨j, _ | _⟩ <;> simp [complexFrame, Pi.norm_single]

theorem complexFrame_coord_vec {n : ℕ} (s s' : ComplexDerivativeSlot n) :
    (complexFrame n).coord s' ((complexFrame n).vec s) = if s' = s then 1 else 0 := by
  rcases s with ⟨j, _ | _⟩ <;> rcases s' with ⟨j', _ | _⟩ <;>
    by_cases h : j' = j <;> simp [complexFrame, h, Pi.single_apply]

/-- A word jet is bounded by the full iterated derivative. -/
theorem norm_complexVectorJet_le {n : ℕ} {f : ComplexSpace n → ComplexSpace q}
    {O : Set (ComplexSpace n)} (hO : IsOpen O) {k : ℕ} (hf : ContDiffOn ℝ k f O)
    (word : List (ComplexDerivativeSlot n)) (hw : word.length ≤ k) {x : ComplexSpace n}
    (hx : x ∈ O) :
    ‖complexVectorJet word f x‖ ≤
      ‖iteratedFDeriv ℝ (word.map (complexFrame n).vec).length f x‖ := by
  rw [complexVectorJet_eq_dirJet hO hf word hw x hx,
    dirJet_eq_iteratedFDeriv hO hf _ (by simpa using hw) x hx]
  refine ((iteratedFDeriv ℝ _ f x).le_opNorm _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  simp only [List.get_eq_getElem, List.getElem_map]
  exact norm_complexFrame_vec_le _

theorem complexTubeField_differentiableAt (P : ComplexTubeEquation p q) {y : ComplexSpace p}
    {x : ComplexSpace q} (h : (y, x) ∈ P.tube) :
    DifferentiableAt ℝ (complexTubeField P) (Fin.append y x) :=
  ((complexTubeField_contDiffOn P).contDiffAt ((flatTube_open P).mem_nhds
    (append_mem_flatTube P h))).differentiableAt (by simp)

theorem fderiv_tube_unknown (P : ComplexTubeEquation p q) {y : ComplexSpace p}
    {x : ComplexSpace q} (h : (y, x) ∈ P.tube) :
    fderiv ℝ (fun v => P.equation (y, v)) x =
      (fderiv ℝ (complexTubeField P) (Fin.append y x)).comp (cUnk p q) := by
  have hfun : (fun v => P.equation (y, v)) =
      fun v => complexTubeField P (cSrc p q y + cUnk p q v) := by
    funext v; rw [cSrc_add_cUnk, complexTubeField_append]
  rw [hfun]
  have hd := complexTubeField_differentiableAt P h
  rw [← cSrc_add_cUnk] at hd
  have h2 := (hd.hasFDerivAt.comp x ((cUnk p q).hasFDerivAt.const_add (cSrc p q y))).fderiv
  rw [cSrc_add_cUnk] at h2
  exact h2

/-- A tube root as an implicit graph in flattened coordinates. -/
def tubeGraph {N : ℕ} {P : ComplexTubeEquation p q} {T : ComplexTubeTrial P N}
    (R : ComplexTubeRoot T) (r : ℕ) :
    ImplicitGraph (ComplexSpace p) (ComplexSpace q) (ComplexSpace (p + q)) where
  A := cSrc p q
  B := cUnk p q
  v := R.value
  F := complexTubeField P
  U := P.sourceDomain
  V := flatTube P
  order := r
  U_open := P.source_open
  V_open := flatTube_open P
  F_smooth := (complexTubeField_contDiffOn P).of_le (by simp)
  v_smooth := R.smooth.of_le (by simp)
  maps := fun y hy => by rw [cSrc_add_cUnk]; exact append_mem_flatTube P (R.room y hy)
  zero := fun y hy => by rw [cSrc_add_cUnk, complexTubeField_append]; exact R.equation y hy
  jacobian := R.jacobian
  jacobian_eq := fun y hy => by
    rw [cSrc_add_cUnk, ← fderiv_tube_unknown P (R.room y hy)]
    exact R.actual_jacobian y hy

theorem tubeGraph_point {N : ℕ} {P : ComplexTubeEquation p q} {T : ComplexTubeTrial P N}
    (R : ComplexTubeRoot T) (r : ℕ) (y : ComplexSpace p) :
    (tubeGraph R r).point y = Fin.append y (R.value y) := cSrc_add_cUnk _ _

/-- Field derivative bounds from independent word bounds. -/
theorem field_iteratedFDeriv_le {P : ComplexTubeEquation p q} {r : ℕ} {M L : ℝ}
    (hFB : ComplexRootFieldBounds P r M L) (hM : 0 ≤ M) {y : ComplexSpace p}
    (hy : y ∈ P.sourceDomain) {x : ComplexSpace q} (hx : (y, x) ∈ P.tube) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j ≤ r + 1) :
    ‖iteratedFDeriv ℝ j (complexTubeField P) (Fin.append y x)‖ ≤
      (Fintype.card (ComplexDerivativeSlot (p + q)) : ℝ) ^ j * M :=
  (complexFrame (p + q)).norm_le _ hM fun t => by
    rw [← complexVectorJet_ofFn (flatTube_open P)
      ((complexTubeField_contDiffOn P).of_le (by simp)) t le_rfl
      (append_mem_flatTube P hx)]
    exact hFB.derivative _ (by simp; omega) (by simpa using hj) y hy x hx

/-- Marked field derivatives from marked independent word bounds. -/
theorem field_marked_le {P : ComplexTubeEquation p q} {r : ℕ}
    {slots : Finset (ComplexDerivativeSlot p)} {small : ComplexSpace p → ℝ}
    (hMk : ComplexMarkedFieldBounds P r slots small) {y : ComplexSpace p}
    (hy : y ∈ P.sourceDomain) {x : ComplexSpace q} (hx : (y, x) ∈ P.tube) {j : ℕ}
    (hj : j ≤ r) (w : Fin j → ComplexSpace (p + q)) (k₀ : Fin j)
    (hw : ∀ s ∉ (complexTubeSourceSlot '' (slots : Set (ComplexDerivativeSlot p))),
      (complexFrame (p + q)).coord s (w k₀) = 0) :
    ‖iteratedFDeriv ℝ j (complexTubeField P) (Fin.append y x) w‖ ≤
      (Fintype.card (ComplexDerivativeSlot (p + q)) : ℝ) ^ j * small y * ∏ k, ‖w k‖ :=
  (complexFrame (p + q)).norm_apply_le_marked _ _ (hMk.nonnegative y hy)
    (fun t ⟨k, hk⟩ => by
      rw [← complexVectorJet_ofFn (flatTube_open P)
        ((complexTubeField_contDiffOn P).of_le (by simp)) t le_rfl
        (append_mem_flatTube P hx)]
      obtain ⟨slot, hslot, hs⟩ := hk
      refine hMk.derivative _ (by simpa using hj) ⟨slot, hslot, ?_⟩ y hy x hx
      rw [List.mem_ofFn]
      exact ⟨k, hs.symm⟩)
    w k₀ hw

end Hilbert16.ImplicitRoots
