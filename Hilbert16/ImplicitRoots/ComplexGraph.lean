import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFieldBounds
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexTubeFieldAppend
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

@[simp] theorem cSplit_append (y : ComplexSpace p) (x : ComplexSpace q) :
    cSplit p q (Fin.append y x) = (y, x) := by
  ext j <;> simp [cSplit]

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

end Hilbert16.ImplicitRoots
