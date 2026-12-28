import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningTaylorCoefficient
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorExpansion
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorFibers
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.PolynomialSubstitutionJets
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RemainderComposition
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.WeightedProductJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.IndependentRemainder
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The owning transition of an analytic substitution

At an owning transition each input is the outer tuple plus an increment. The increment is the
sum of the exponentially weighted positive children of the input and of the input's own
transition remainder. The analytic operation of the inner tuple, minus the retained children of
the output, is then the sum of three terms: the Taylor remainder at the outer tuple, the change of
the Taylor polynomial when the input remainders are removed from the increment, and the weighted
output fibers of exponent beyond the retained ones. The identity is exact, at every point and
for all independent derivatives.
Source: `04-calculus.tex:245–313,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.AnalyticOperations
open Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

variable {s d : ℕ}

/-- The pair of a base and an increment, in the argument coordinates of the remainder. -/
def argument (y v : ComplexSpace s) : ComplexSpace (s + s) := Fin.append y v

@[simp] theorem base_argument (y v : ComplexSpace s) : base (argument y v) = y := by
  funext i
  simp [base, argument]

@[simp] theorem increment_argument (y v : ComplexSpace s) :
    increment (argument y v) = v := by
  funext i
  exact Fin.append_right y v i

/-- The increment of finitely many exponentially weighted children of each input. -/
def weightedIncrement (children : Fin s → Finset ℝ) (Z : ℂ) (value : Fin s → ℝ → ℂ) :
    ComplexSpace s :=
  fun i => ∑ a : ↥(children i), Complex.exp (-(a.val : ℂ) * Z) * value i a.val

/-- No retained colored word has an exponent outside the finite set of exponents. -/
theorem fiber_eq_zero {children : Fin s → Finset ℝ} {N : ℕ} {f : ComplexSpace s → ℂ}
    {y : ComplexSpace s} {value : Fin s → ℝ → ℂ} {a : ℝ}
    (ha : a ∉ finiteTaylorExponents children N) :
    finiteTaylorFiberCoefficient children N f y value a = 0 := by
  classical
  unfold finiteTaylorFiberCoefficient
  apply Finset.sum_eq_zero
  intro u hu
  exfalso
  apply ha
  unfold finiteTaylorExponents
  exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩

/-- The exact owning identity at one point. The retained exponents `S` are arbitrary; the
terms of the fibers outside `S` are those of the third sum.
Source: `04-calculus.tex:280–306,632–647`. -/
theorem owning_identity (children : Fin s → Finset ℝ) (N : ℕ) (f : ComplexSpace s → ℂ)
    (y u : ComplexSpace s) (Z : ℂ) (value : Fin s → ℝ → ℂ) (S : Finset ℝ) :
    f u - ∑ a ∈ S, Complex.exp (-(a : ℂ) * Z) *
        finiteTaylorFiberCoefficient children N f y value a =
      remainder N f (argument y (u - y)) +
        (polynomial N f y (u - y) -
          polynomial N f y (weightedIncrement children Z value)) +
        ∑ a ∈ (finiteTaylorExponents children N).filter (· ∉ S),
          Complex.exp (-(a : ℂ) * Z) * finiteTaylorFiberCoefficient children N f y value a := by
  classical
  let g : ℝ → ℂ := fun a =>
    Complex.exp (-(a : ℂ) * Z) * finiteTaylorFiberCoefficient children N f y value a
  have hgrouped : polynomial N f y (weightedIncrement children Z value) =
      ∑ a ∈ finiteTaylorExponents children N, g a :=
    polynomial_weighted_children_grouped children N f y value Z
  have hS : ∑ a ∈ S, g a = ∑ a ∈ (finiteTaylorExponents children N).filter (· ∈ S), g a := by
    symm
    apply Finset.sum_subset
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
    · intro a _ ha
      have hnot : a ∉ finiteTaylorExponents children N := by
        intro hmem
        exact ha (Finset.mem_filter.mpr ⟨hmem, by assumption⟩)
      change Complex.exp (-(a : ℂ) * Z) *
        finiteTaylorFiberCoefficient children N f y value a = 0
      rw [fiber_eq_zero hnot, mul_zero]
  have hsplit := Finset.sum_filter_add_sum_filter_not (finiteTaylorExponents children N)
    (· ∈ S) g
  have hrem : remainder N f (argument y (u - y)) = f u - polynomial N f y (u - y) := by
    unfold remainder
    rw [base_argument, increment_argument, add_sub_cancel]
  change f u - ∑ a ∈ S, g a = remainder N f (argument y (u - y)) +
    (polynomial N f y (u - y) - polynomial N f y (weightedIncrement children Z value)) +
      ∑ a ∈ (finiteTaylorExponents children N).filter (· ∉ S), g a
  rw [hrem, hgrouped, hS, ← hsplit]
  ring

/-! ## Smoothness of the pieces -/

section Smooth

variable {V : Set (ComplexSpace d)} {U : Set (ComplexSpace s)} {f : ComplexSpace s → ℂ}

theorem argument_smooth {y v : ComplexSpace d → ComplexSpace s}
    (hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V)
    (hv : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => v x i) V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => argument (y x) (v x)) V := by
  apply contDiffOn_pi.mpr
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have h : (fun x => argument (y x) (v x) (Fin.castAdd s i)) = fun x => y x i :=
      funext fun x => Fin.append_left (y x) (v x) i
    rw [h]
    exact hy i
  · have h : (fun x => argument (y x) (v x) (Fin.natAdd s i)) = fun x => v x i :=
      funext fun x => Fin.append_right (y x) (v x) i
    rw [h]
    exact hv i

theorem tuple_smooth {y : ComplexSpace d → ComplexSpace s}
    (hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V) :
    ContDiffOn ℝ (⊤ : ℕ∞) y V :=
  contDiffOn_pi.mpr hy

/-- A coordinate derivative of the operation along a tuple in its domain is smooth. -/
theorem coordinateJet_smooth (hf : AnalyticOnNhd ℂ f U) (word : List (Fin s))
    {y : ComplexSpace d → ComplexSpace s}
    (hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V) (hyU : MapsTo y V U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => analyticCoordinateJet word f (y x)) V :=
  (AnalyticOnNhd.contDiffOn_of_completeSpace
    (AnalyticOnNhd.restrictScalars (𝕜 := ℝ) (analyticCoordinateJet_on word hf))).comp
      (tuple_smooth hy) hyU

theorem operation_smooth (hf : AnalyticOnNhd ℂ f U) {u : ComplexSpace d → ComplexSpace s}
    (hu : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => u x i) V) (huU : MapsTo u V U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (u x)) V :=
  (AnalyticOnNhd.contDiffOn_of_completeSpace
    (AnalyticOnNhd.restrictScalars (𝕜 := ℝ) hf)).comp (tuple_smooth hu) huU

theorem polynomial_smooth (hf : AnalyticOnNhd ℂ f U) (N : ℕ)
    {y v : ComplexSpace d → ComplexSpace s}
    (hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V) (hyU : MapsTo y V U)
    (hv : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => v x i) V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => polynomial N f (y x) (v x)) V := by
  unfold polynomial
  apply ContDiffOn.sum
  intro p _
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro color _
  exact (coordinateJet_smooth hf _ hy hyU).mul (contDiffOn_prod fun q _ => hv (color q))

theorem remainder_smooth (hf : AnalyticOnNhd ℂ f U) (N : ℕ)
    {y v : ComplexSpace d → ComplexSpace s}
    (hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V)
    (hv : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => v x i) V)
    (hroom : MapsTo (fun x => argument (y x) (v x)) V (room U)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (remainder N f ∘ fun x => argument (y x) (v x)) V :=
  (contDiffOn_remainder hf N _).comp (argument_smooth hy hv) hroom

theorem weightedIncrement_smooth (children : Fin s → Finset ℝ)
    {Z : ComplexSpace d → ℂ} (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z V)
    {value : Fin s → ℝ → ComplexSpace d → ℂ}
    (hval : ∀ i, ∀ a ∈ children i, ContDiffOn ℝ (⊤ : ℕ∞) (value i a) V) (i : Fin s) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => weightedIncrement children (Z x) (fun i a => value i a x) i) V := by
  unfold weightedIncrement
  apply ContDiffOn.sum
  intro a _
  exact ((contDiffOn_const.mul hZ).cexp).mul (hval i a.val a.property)

/-- One weighted fiber of the output is smooth. -/
theorem weightedFiber_smooth (hf : AnalyticOnNhd ℂ f U) (children : Fin s → Finset ℝ) (N : ℕ)
    {y : ComplexSpace d → ComplexSpace s}
    (hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V) (hyU : MapsTo y V U)
    {Z : ComplexSpace d → ℂ} (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z V)
    {value : Fin s → ℝ → ComplexSpace d → ℂ}
    (hval : ∀ i, ∀ a ∈ children i, ContDiffOn ℝ (⊤ : ℕ∞) (value i a) V) (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Complex.exp (-(a : ℂ) * Z x) *
      finiteTaylorFiberCoefficient children N f (y x) (fun i c => value i c x) a) V := by
  classical
  apply ((contDiffOn_const.mul hZ).cexp).mul
  unfold finiteTaylorFiberCoefficient
  apply ContDiffOn.sum
  intro u _
  unfold finiteTaylorCoefficient
  exact (contDiffOn_const.mul (coordinateJet_smooth hf _ hy hyU)).mul
    (contDiffOn_prod fun q _ => hval _ _ (u.2.2 q).property)

end Smooth

/-! ## Linearity of independent jets -/

section Linear

variable {V : Set (ComplexSpace d)}

theorem jet_add (hV : IsOpen V) {g h : ComplexSpace d → ℂ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g V) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h V)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ V) :
    complexIndependentJet word (fun y => g y + h y) x =
      complexIndependentJet word g x + complexIndependentJet word h x :=
  Hilbert16.PacketCalculus.complexIndependentJet_add_all word g h V hV
    (Hilbert16.PacketCalculus.smooth_jets_differentiable g V hV hg)
    (Hilbert16.PacketCalculus.smooth_jets_differentiable h V hV hh) x hx

/-- Every independent derivative of the zero function vanishes. -/
theorem jet_zero (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    complexIndependentJet word (fun _ => (0 : ℂ)) x = 0 := by
  induction word generalizing x with
  | nil => rfl
  | cons slot rest ih =>
    obtain ⟨j, imaginary⟩ := slot
    have h : complexIndependentJet rest (fun _ => (0 : ℂ)) = fun _ => 0 := funext ih
    simp only [complexIndependentJet]
    rw [h, fderiv_const_apply]
    rfl

theorem jet_sum (hV : IsOpen V) {ι : Type} (I : Finset ι) (g : ι → ComplexSpace d → ℂ)
    (hg : ∀ a ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (g a) V)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ V) :
    complexIndependentJet word (fun y => ∑ a ∈ I, g a y) x =
      ∑ a ∈ I, complexIndependentJet word (g a) x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact jet_zero word x
  | insert a I ha ih =>
      have hrest : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b ∈ I, g b y) V :=
        ContDiffOn.sum fun b hb => hg b (Finset.mem_insert_of_mem hb)
      simp only [Finset.sum_insert ha]
      rw [jet_add hV (hg a (Finset.mem_insert_self a I)) hrest word hx,
        ih fun b hb => hg b (Finset.mem_insert_of_mem hb)]

theorem jet_congr (hV : IsOpen V) {g h : ComplexSpace d → ℂ} (heq : EqOn g h V)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ V) :
    complexIndependentJet word g x = complexIndependentJet word h x := by
  induction word generalizing x with
  | nil => exact heq hx
  | cons slot rest ih =>
    obtain ⟨j, imaginary⟩ := slot
    simp only [complexIndependentJet]
    have hrest : EqOn (complexIndependentJet rest g) (complexIndependentJet rest h) V :=
      fun y hy => ih hy
    rw [Filter.EventuallyEq.fderiv_eq (hrest.eventuallyEq_of_mem (hV.mem_nhds hx))]

end Linear

/-! ## The owning identity for all independent derivatives -/

/-- Every independent derivative of the owning transition remainder is the sum of the
derivatives of the Taylor remainder, of the polynomial change and of the weighted fibers beyond
the retained exponents. Both tuples stay in the operation's domain on the open room.
Source: `04-calculus.tex:291–306,632–647`. -/
theorem owning_jet {V : Set (ComplexSpace d)} (hV : IsOpen V) {U : Set (ComplexSpace s)}
    {f : ComplexSpace s → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (children : Fin s → Finset ℝ) (N : ℕ) (S : Finset ℝ)
    {y u : ComplexSpace d → ComplexSpace s}
    (hy : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => y x i) V)
    (hu : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => u x i) V)
    (hyU : MapsTo y V U) (huU : MapsTo u V U)
    {Z : ComplexSpace d → ℂ} (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z V)
    {value : Fin s → ℝ → ComplexSpace d → ℂ}
    (hval : ∀ i, ∀ a ∈ children i, ContDiffOn ℝ (⊤ : ℕ∞) (value i a) V)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ V) :
    complexIndependentJet word (fun x => f (u x) - ∑ a ∈ S, Complex.exp (-(a : ℂ) * Z x) *
        finiteTaylorFiberCoefficient children N f (y x) (fun i c => value i c x) a) x =
      complexIndependentJet word
          (remainder N f ∘ fun x => argument (y x) (u x - y x)) x +
        complexIndependentJet word (fun x => polynomial N f (y x) (u x - y x) -
          polynomial N f (y x)
            (weightedIncrement children (Z x) (fun i c => value i c x))) x +
        ∑ a ∈ (finiteTaylorExponents children N).filter (· ∉ S),
          complexIndependentJet word (fun x => Complex.exp (-(a : ℂ) * Z x) *
            finiteTaylorFiberCoefficient children N f (y x) (fun i c => value i c x) a) x := by
  classical
  have hv : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (u x - y x) i) V :=
    fun i => (hu i).sub (hy i)
  have hroom : MapsTo (fun x => argument (y x) (u x - y x)) V (room U) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [base_argument]
      exact hyU hx
    · rw [base_argument, increment_argument, add_sub_cancel]
      exact huU hx
  have hw : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => weightedIncrement children (Z x) (fun i c => value i c x) i) V :=
    weightedIncrement_smooth children hZ hval
  have hA := remainder_smooth hf N hy hv hroom
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => polynomial N f (y x) (u x - y x) -
      polynomial N f (y x) (weightedIncrement children (Z x) (fun i c => value i c x))) V :=
    (polynomial_smooth hf N hy hyU hv).sub (polynomial_smooth hf N hy hyU hw)
  have hC : ∀ a ∈ (finiteTaylorExponents children N).filter (· ∉ S),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Complex.exp (-(a : ℂ) * Z x) *
        finiteTaylorFiberCoefficient children N f (y x) (fun i c => value i c x) a) V :=
    fun a _ => weightedFiber_smooth hf children N hy hyU hZ hval a
  rw [jet_congr hV (fun x _ => owning_identity children N f (y x) (u x) (Z x)
    (fun i c => value i c x) S) word hx]
  have hAB := jet_add hV (hA.add hB) (ContDiffOn.sum hC) word hx
  have hA' := jet_add hV hA hB word hx
  have hC' := jet_sum hV _ _ hC word hx
  simp only [Function.comp_apply] at hAB hA' hC' ⊢
  rw [hAB, hA', hC']

#print axioms owning_identity
#print axioms owning_jet

end Hilbert16.CleanRoom.PositiveAnalytic
