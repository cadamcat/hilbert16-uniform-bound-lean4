import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ChartRing
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.RawTransition
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SheetExpansion
import Hilbert16.CleanRoom.Calculus.StagedOrder
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Growth and defects of the re-expanded raw functions on one sheet

A point carries one sheet over the inputs, a reading of the old raw functions at one depth, a free scale and a free mass.
When the old raw functions at finitely many labels have derivatives below a small power of the scale, and their
anti-Cauchy–Riemann derivatives below the mass times such a power, the re-expanded raw function on the sheet has the same
two bounds. The labels do not depend on the number of derivatives. The defects of the sheet come from the equations. As the
scale is free, a growth of the old raw functions at any constant gives a growth of the re-expanded one at another constant,
and as the mass is free, the defects of the latter are bounded by the sum of the old defects.
Source: `04-calculus.tex:59–71,95–127,943–977,1018–1049`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

/-! ### Chain rules -/

section Chain

variable {d e : ℕ}

theorem wirtBar_congr {f g : ComplexSpace e → ℂ} {x : ComplexSpace e} (h : f =ᶠ[𝓝 x] g) (c : Fin e) :
    wirtBar c f =ᶠ[𝓝 x] wirtBar c g := by
  filter_upwards [slotD_congr h (c, false), slotD_congr h (c, true)] with y h1 h2
  simp only [wirtBar, h1, h2]

theorem wirt_split (a b p r : ℂ) :
    (1 / 2 : ℂ) * (((a.re : ℂ) * p + (a.im : ℂ) * r) + Complex.I * ((b.re : ℂ) * p + (b.im : ℂ) * r)) =
      ((1 / 2 : ℂ) * (p - Complex.I * r)) * ((1 / 2 : ℂ) * (a + Complex.I * b)) +
        ((1 / 2 : ℂ) * (p + Complex.I * r)) * (starRingEnd ℂ) ((1 / 2 : ℂ) * (a - Complex.I * b)) := by
  have conj (z : ℂ) : (starRingEnd ℂ) z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have split (z : ℂ) : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  rw [_root_.map_mul, _root_.map_sub, _root_.map_mul, Complex.conj_I, conj a, conj b, map_div₀, _root_.map_one, map_ofNat]
  linear_combination ((1 / 2 : ℂ) * r * ((a.im : ℂ) + (b.im : ℂ) * Complex.I)) * Complex.I_sq -
    ((1 / 4 : ℂ) * (p - Complex.I * r)) * split a - ((1 / 4 : ℂ) * (p - Complex.I * r) * Complex.I) * split b

/-- The chain rule for the anti-Cauchy–Riemann derivative. Source: `04-calculus.tex:905–941,1012–1031`. -/
theorem wirtBar_comp {u : ComplexSpace e → ℂ} {φ : ComplexSpace d → ComplexSpace e} {x : ComplexSpace d}
    (hu : SmoothAt u (φ x)) (hφ : ∀ l, SmoothAt (fun y => φ y l) x) (c : Fin d) :
    wirtBar c (fun y => u (φ y)) =ᶠ[𝓝 x] fun y => ∑ l, (wirt l u (φ y) * wirtBar c (fun y => φ y l) y +
      wirtBar l u (φ y) * (starRingEnd ℂ) (wirt c (fun y => φ y l) y)) := by
  filter_upwards [slotD_comp hu hφ (c, false), slotD_comp hu hφ (c, true)] with y h1 h2
  change (1 / 2 : ℂ) * (slotD (c, false) (fun y => u (φ y)) y + Complex.I * slotD (c, true) (fun y => u (φ y)) y) = _
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => wirt_split _ _ _ _

theorem SmoothAt.jet_SheetGrowth {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x)
    (w : List (ComplexDerivativeSlot d)) : SmoothAt (complexIndependentJet w f) x := by
  induction w with
  | nil => exact h
  | cons s w ih =>
    rw [jet_cons]
    exact ih.slotD s

theorem slotD_const_mul {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) (a : ℂ)
    (s : ComplexDerivativeSlot d) : slotD s (fun y => a * f y) =ᶠ[𝓝 x] fun y => a * slotD s f y := by
  have := slotD_combination h (contDiffAt_const (c := (0 : ℂ))) a 0 s
  simpa using this

theorem jet_const_mul {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) (a : ℂ)
    (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (fun y => a * f y) =ᶠ[𝓝 x] fun y => a * complexIndependentJet w f y := by
  induction w with
  | nil => exact EventuallyEq.rfl
  | cons s w ih =>
    rw [jet_cons, jet_cons]
    exact (slotD_congr ih s).trans (slotD_const_mul (h.jet_SheetGrowth w) a s)

theorem wirt_const_mul {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) (a : ℂ) (c : Fin d) :
    wirt c (fun y => a * f y) =ᶠ[𝓝 x] fun y => a * wirt c f y := by
  filter_upwards [slotD_const_mul h a (c, false), slotD_const_mul h a (c, true)] with y h1 h2
  simp only [wirt, h1, h2]
  ring

end Chain

/-! ### Orders at a mass -/

section Mass

variable {I T : Type*} [SemilatticeSup T] [OrderBot T] {d e q : ℕ} {H : T → Filter I} {Λ : I → ℝ}
  {X : I → ComplexSpace d}

theorem Order.conj (Q : Stages H Λ) {M : ℝ} {u : I → ComplexSpace d → ℂ} (h : Order H Λ X M u) :
    Order H Λ X M fun i y => (starRingEnd ℂ) (u i y) := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, fun N => (h N).conj (Q.large t)⟩

/-- The families of order zero form a ring. Source: `04-calculus.tex:101–109`. -/
def orderRing (Q : Stages H Λ) (X : I → ComplexSpace d) : Subring (I → ComplexSpace d → ℂ) where
  carrier := {u | Order H Λ X 0 u}
  one_mem' := .first fun N => JetOrder.bounded Q.first_large N (c := fun _ => 1) (Eventually.of_forall fun _ => le_rfl)
  zero_mem' := Order.zero 0
  mul_mem' h k := by
    have := h.mul Q k
    rwa [zero_add] at this
  add_mem' h k := h.add Q k
  neg_mem' h := h.neg

/-- Order zero after division by a mass. Source: `04-calculus.tex:101–127`. -/
def MassOrder (H : T → Filter I) (Λ σ : I → ℝ) (X : I → ComplexSpace d) (v : I → ComplexSpace d → ℂ) : Prop :=
  Order H Λ X 0 fun i x => ((σ i : ℂ))⁻¹ * v i x

namespace MassOrder

variable (Q : Stages H Λ) {σ : I → ℝ} {u v : I → ComplexSpace d → ℂ}

theorem zero : MassOrder H Λ σ X (0 : I → ComplexSpace d → ℂ) :=
  (Order.zero 0).same fun i x => (mul_zero _).symm

theorem neg (h : MassOrder H Λ σ X v) : MassOrder H Λ σ X (-v) :=
  (Order.neg h).same fun i x => (mul_neg _ _).symm

include Q in
theorem add (hu : MassOrder H Λ σ X u) (hv : MassOrder H Λ σ X v) : MassOrder H Λ σ X (u + v) :=
  (Order.add Q hu hv).same fun i x => (mul_add _ _ _).symm

include Q in
theorem sum {ι : Type*} (S : Finset ι) {u : ι → I → ComplexSpace d → ℂ} (h : ∀ j ∈ S, MassOrder H Λ σ X (u j)) :
    MassOrder H Λ σ X (∑ j ∈ S, u j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact zero
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j S)).add Q (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

include Q in
theorem mul (hu : Order H Λ X 0 u) (hv : MassOrder H Λ σ X v) : MassOrder H Λ σ X (u * v) := by
  have := hu.mul Q hv
  rw [zero_add] at this
  exact this.same fun i x => mul_left_comm _ _ _

include Q in
theorem congr (h : MassOrder H Λ σ X u) {t' : T} (eq : ∀ᶠ i in H t', u i =ᶠ[𝓝 (X i)] v i) : MassOrder H Λ σ X v :=
  Order.congr Q h (t' := t') (eq.mono fun i hi => hi.mono fun x hx => by
    beta_reduce
    rw [hx])

include Q in
theorem wirt (h : MassOrder H Λ σ X v) {t' : T} (smooth : ∀ᶠ i in H t', SmoothAt (v i) (X i)) (c : Fin d) :
    MassOrder H Λ σ X fun i => wirt c (v i) :=
  Order.congr Q (Order.wirt Q h c) (t' := t') (smooth.mono fun _ hi => wirt_const_mul hi _ c)

end MassOrder

/-- The families of order zero with anti-Cauchy–Riemann derivatives of order zero at the mass form a ring.
Source: `04-calculus.tex:101–127,943–966`. -/
def boundedRing (Q : Stages H Λ) (σ : I → ℝ) (X : I → ComplexSpace d) : Subring (I → ComplexSpace d → ℂ) where
  carrier := {u | Order H Λ X 0 u ∧ ∀ l, MassOrder H Λ σ X fun i => wirtBar l (u i)}
  one_mem' := by
    refine ⟨(orderRing Q X).one_mem, fun l => MassOrder.zero.congr Q (t' := ⊥) (Eventually.of_forall fun i => ?_)⟩
    exact Eventually.of_forall fun x => (congrFun (wirtBar_const l 1) x).symm
  zero_mem' := by
    refine ⟨Order.zero 0, fun l => MassOrder.zero.congr Q (t' := ⊥) (Eventually.of_forall fun i => ?_)⟩
    exact Eventually.of_forall fun x => (congrFun (wirtBar_const l 0) x).symm
  mul_mem' {u v} hu hv := by
    refine ⟨(orderRing Q X).mul_mem hu.1 hv.1, fun l => ?_⟩
    obtain ⟨t, a⟩ := hu.1.smooth
    obtain ⟨t', b⟩ := hv.1.smooth
    refine ((MassOrder.mul Q hv.1 (hu.2 l)).add Q (MassOrder.mul Q hu.1 (hv.2 l))).congr Q (t' := t ⊔ t') ?_
    filter_upwards [a.filter_mono (Q.anti le_sup_left), b.filter_mono (Q.anti le_sup_right)] with i a b
    filter_upwards [wirtBar_mul a b l] with x hx
    refine Eq.trans ?_ hx.symm
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  add_mem' {u v} hu hv := by
    refine ⟨hu.1.add Q hv.1, fun l => ?_⟩
    obtain ⟨t, a⟩ := hu.1.smooth
    obtain ⟨t', b⟩ := hv.1.smooth
    refine ((hu.2 l).add Q (hv.2 l)).congr Q (t' := t ⊔ t') ?_
    filter_upwards [a.filter_mono (Q.anti le_sup_left), b.filter_mono (Q.anti le_sup_right)] with i a b
    exact (wirtBar_add a b l).symm
  neg_mem' {u} hu := by
    refine ⟨hu.1.neg, fun l => (hu.2 l).neg.congr Q (t' := ⊥) (Eventually.of_forall fun i => ?_)⟩
    refine Eventually.of_forall fun x => ?_
    change -wirtBar l (u i) x = wirtBar l (-u i) x
    rw [wirtBar_neg]
    rfl

namespace Bounded

variable (Q : Stages H Λ) {σ : I → ℝ} {u : I → ComplexSpace d → ℂ}

include Q in
theorem const (c : ℂ) : (fun _ _ => c : I → ComplexSpace d → ℂ) ∈ boundedRing Q σ X := by
  refine ⟨.first fun N => JetOrder.bounded Q.first_large N (Eventually.of_forall fun _ => le_rfl), fun l => ?_⟩
  refine MassOrder.zero.congr Q (t' := ⊥) (Eventually.of_forall fun i => ?_)
  exact Eventually.of_forall fun x => (congrFun (wirtBar_const l c) x).symm

include Q in
theorem wirt (h : u ∈ boundedRing Q σ X) (c : Fin d) : (fun i => wirt c (u i)) ∈ boundedRing Q σ X := by
  refine ⟨h.1.wirt Q c, fun l => ?_⟩
  obtain ⟨t, a⟩ := h.1.smooth
  exact ((h.2 l).wirt Q (a.mono fun _ hi => hi.wirtBar l) c).congr Q (a.mono fun _ hi => (wirtBar_wirt hi l c).symm)

include Q in
theorem inv (h : u ∈ boundedRing Q σ X) {c : ℝ} (c0 : 0 < c) (low : ∀ᶠ i in H ⊥, c ≤ ‖u i (X i)‖) :
    (fun i x => (u i x)⁻¹) ∈ boundedRing Q σ X := by
  have one := h.1.inv Q c0 low
  refine ⟨one, fun l => ?_⟩
  obtain ⟨t, a⟩ := h.1.smooth
  refine (MassOrder.mul Q ((orderRing Q X).mul_mem one one) (h.2 l)).neg.congr Q (t' := t) ?_
  filter_upwards [a, Q.first low t] with i a b
  have nz : u i (X i) ≠ 0 := fun z => by
    rw [z, norm_zero] at b
    exact absurd b (not_le.mpr c0)
  filter_upwards [wirtBar_inv a nz l] with x hx
  refine Eq.trans ?_ hx.symm
  simp only [Pi.neg_apply, Pi.mul_apply]
  ring

end Bounded

/-! ### Substitution of a sheet -/

/-- A family of maps whose first derivatives have order zero. Source: `04-calculus.tex:948–961`. -/
structure TameMap (H : T → Filter I) (Λ : I → ℝ) (X : I → ComplexSpace d) (φ : I → ComplexSpace d → ComplexSpace e) : Prop where
  smooth : ∀ᶠ i in H ⊥, ∀ l, SmoothAt (fun y => φ i y l) (X i)
  tame : ∀ l s N, JetOrder (H ⊥) Λ X N 0 fun i => slotD s fun y => φ i y l

namespace TameMap

variable (Q : Stages H Λ) {φ : I → ComplexSpace d → ComplexSpace e} (S : TameMap H Λ X φ) {σ : I → ℝ}
  {u : I → ComplexSpace e → ℂ}

include Q S in
theorem comp {M : ℝ} (h : Order H Λ (fun i => φ i (X i)) M u) : Order H Λ X M fun i y => u i (φ i y) := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, fun N => (h N).comp (Q.large t) (Q.first S.smooth t) fun l s => Order.later Q bot_le (S.tame l s N)⟩

include Q S in
theorem comp_mass (h : MassOrder H Λ σ (fun i => φ i (X i)) u) : MassOrder H Λ σ X fun i y => u i (φ i y) := S.comp Q h

include Q S in
theorem wirt (c : Fin d) (l : Fin e) : Order H Λ X 0 fun i => wirt c fun y => φ i y l :=
  .first fun N => ((S.tame l (c, false) N).sub Q.first_large ((S.tame l (c, true) N).smul Q.first_large Complex.I)).smul
    Q.first_large (1 / 2)

include Q S in
/-- The part of a defect which comes from the function. -/
theorem outer_defect (h : u ∈ boundedRing Q σ fun i => φ i (X i)) (c : Fin d) :
    MassOrder H Λ σ X (∑ l, (fun i y => (starRingEnd ℂ) (Series.wirt c (fun y => φ i y l) y)) *
      fun i y => wirtBar l (u i) (φ i y)) :=
  MassOrder.sum Q _ fun l _ => MassOrder.mul Q ((S.wirt Q c l).conj Q) (S.comp_mass Q (h.2 l))

include S in
/-- A bounded family on maps with bounded defects is bounded. Source: `04-calculus.tex:905–961,1012–1031`. -/
theorem comp_bounded (h : u ∈ boundedRing Q σ fun i => φ i (X i))
    (bars : ∀ c l, MassOrder H Λ σ X fun i => wirtBar c fun y => φ i y l) : (fun i y => u i (φ i y)) ∈ boundedRing Q σ X := by
  refine ⟨S.comp Q h.1, fun c => ?_⟩
  obtain ⟨t, a⟩ := h.1.smooth
  have inner := MassOrder.sum Q Finset.univ fun l _ => MassOrder.mul Q (S.comp Q (h.1.wirt Q l)) (bars c l)
  refine (inner.add Q (S.outer_defect Q h c)).congr Q (t' := t) ?_
  filter_upwards [a, Q.first S.smooth t] with i a b
  filter_upwards [wirtBar_comp a b c] with y hy
  refine Eq.trans ?_ hy.symm
  simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

include S in
/-- The defects of the unknowns of a sheet are paid by those of its equations. Source: `04-calculus.tex:943–977`. -/
theorem solved_defects {j : Fin q → Fin e} (inj : Function.Injective j) {K : Fin q → I → ComplexSpace e → ℂ}
    (hK : ∀ r, K r ∈ boundedRing Q σ fun i => φ i (X i))
    (zero : ∀ᶠ i in H ⊥, ∀ r, ∀ᶠ y in 𝓝 (X i), K r i (φ i y) = 0)
    (base : ∀ᶠ i in H ⊥, ∀ l, (∀ r, j r ≠ l) → ∀ c, ∀ᶠ y in 𝓝 (X i), wirtBar c (fun y => φ i y l) y = 0)
    {δ : ℝ} (δ0 : 0 < δ)
    (low : ∀ᶠ i in H ⊥, δ ≤ ‖Matrix.det (fun r s => fun i => Series.wirt (j s) (K r i)) i (φ i (X i))‖) (c : Fin d) (l : Fin e) :
    MassOrder H Λ σ X fun i => wirtBar c fun y => φ i y l := by
  classical
  by_cases hl : ∃ s, j s = l
  swap
  · refine MassOrder.zero.congr Q (t' := ⊥) ?_
    filter_upwards [base] with i hi
    exact (hi l (fun r e => hl ⟨r, e⟩) c).mono fun y hy => hy.symm
  obtain ⟨s, rfl⟩ := hl
  let N : Matrix (Fin q) (Fin q) (I → ComplexSpace d → ℂ) := fun r s i y => Series.wirt (j s) (K r i) (φ i y)
  let W : Fin q → I → ComplexSpace d → ℂ := fun s i => wirtBar c fun y => φ i y (j s)
  let g : Fin q → I → ComplexSpace d → ℂ := fun r => ∑ l, (fun i y => (starRingEnd ℂ) (Series.wirt c (fun y => φ i y l) y)) *
      fun i y => wirtBar l (K r i) (φ i y)
  have hN (r s : Fin q) : N r s ∈ orderRing Q X := S.comp Q ((hK r).1.wirt Q (j s))
  have hD : N.det ∈ orderRing Q X := det_mem _ hN
  have det : N.det = readOn φ (Matrix.det fun r s => fun i => Series.wirt (j s) (K r i)) :=
    ((readOn φ).map_det (Matrix.of fun r s => fun i => Series.wirt (j s) (K r i))).symm
  have low' : ∀ᶠ i in H ⊥, δ ≤ ‖N.det i (X i)‖ := low.mono fun i hi => by
    rw [det]
    exact hi
  have inv := Order.inv Q hD δ0 low'
  have total := MassOrder.sum Q Finset.univ (u := fun r => ((fun i y => (N.det i y)⁻¹) * N.adjugate s r) * -g r)
    fun r _ => MassOrder.mul Q ((orderRing Q X).mul_mem inv (adjugate_mem _ hN s r)) (S.outer_defect Q (hK r) c).neg
  obtain ⟨t, a⟩ := Order.common Q Finset.univ (M := fun _ : Fin q => 0) (u := K) (X := fun i => φ i (X i)) fun r _ => (hK r).1
  have smoothK : ∀ᶠ i in H t, ∀ r, SmoothAt (K r i) (φ i (X i)) :=
    eventually_all.mpr fun r => (a r (Finset.mem_univ r) 0).smooth
  obtain ⟨t', smoothD⟩ := Order.smooth hD
  refine total.congr Q (t' := t ⊔ t') ?_
  filter_upwards [smoothK.filter_mono (Q.anti le_sup_left), smoothD.filter_mono (Q.anti le_sup_right),
    Q.first S.smooth _, Q.first zero _, Q.first base _, Q.first low' _] with i hK hD hφ zero base low
  have rows : ∀ᶠ y in 𝓝 (X i), ∀ r, ∑ s, N r s i y * W s i y = -g r i y := by
    refine eventually_all.mpr fun r => ?_
    have none : wirtBar c (fun y => K r i (φ i y)) =ᶠ[𝓝 (X i)] 0 :=
      (wirtBar_congr (g := fun _ => 0) (zero r) c).trans (Eventually.of_forall fun y => by rw [wirtBar_const])
    have off : ∀ᶠ y in 𝓝 (X i), ∀ l, (∀ r, j r ≠ l) → wirtBar c (fun y => φ i y l) y = 0 := by
      refine eventually_all.mpr fun l => ?_
      by_cases h : ∀ r, j r ≠ l
      · exact (base l h c).mono fun y hy _ => hy
      · exact Eventually.of_forall fun y h' => absurd h' h
    filter_upwards [none, wirtBar_comp (hK r) hφ c, off] with y h1 h2 h3
    rw [h1, Finset.sum_add_distrib] at h2
    have split : ∑ s, N r s i y * W s i y = ∑ l, Series.wirt l (K r i) (φ i y) * wirtBar c (fun y => φ i y l) y :=
      Fintype.sum_of_injective j inj _ _ (fun l hl => by
        rw [h3 l fun r e => hl ⟨r, e⟩, mul_zero]) fun s => rfl
    have right : g r i y = ∑ l, wirtBar l (K r i) (φ i y) * (starRingEnd ℂ) (Series.wirt c (fun y => φ i y l) y) := by
      simp only [g, Finset.sum_apply, Pi.mul_apply]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [split, right]
    exact eq_neg_of_add_eq_zero_left h2.symm
  have nz : N.det i (X i) ≠ 0 := fun z => by
    rw [z, norm_zero] at low
    exact absurd low (not_le.mpr δ0)
  filter_upwards [rows, hD.continuousAt.eventually_ne nz] with y hy hz
  have matrix : N.det * W s = ∑ r, N.adjugate s r * ∑ s', N r s' * W s' := by
    have h1 : N.adjugate.mulVec (N.mulVec W) = N.det • W := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have := congrFun h1 s
    exact this.symm
  have value := congrFun (congrFun matrix i) y
  simp only [Pi.mul_apply, Finset.sum_apply] at value
  change _ = W s i y
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.neg_apply]
  have rest : N.det i y * W s i y = ∑ r, N.adjugate s r i y * -g r i y := by
    rw [value]
    exact Finset.sum_congr rfl fun r _ => by rw [hy r]
  calc _ = (N.det i y)⁻¹ * ∑ r, N.adjugate s r i y * -g r i y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
    _ = _ := by rw [← rest, inv_mul_cancel_left₀ hz]

end TameMap

end Mass

/-! ### Points of one sheet -/

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean sign : Bool) (p : Fin (m + 1))

/-- One sheet over a point of the inputs, a reading of the old raw functions at a depth, a scale and a mass.
Source: `04-calculus.tex:943–977`. -/
structure SheetPoint where
  scale : ℝ
  mass : ℝ
  point : ComplexSpace (n + k)
  sheet : ComplexSpace (n + k) → ComplexSpace ((n + q) + k)
  read : Reading (sourceAtlas symbols A) sign p

variable {symbols A sign p}

namespace SheetPoint

/-- The sheet solves the equations of the depth over the inputs, where their Jacobian has a lower bound.
Source: `04-calculus.tex:943–977`. -/
structure Exact (c : ℝ) (z : SheetPoint symbols A sign p) : Prop where
  mass_pos : 0 < z.mass
  smooth : ∀ l, SmoothAt (fun y => z.sheet y l) z.point
  base : ∀ l, (∀ r : Fin q, unknownCoordinate n k r ≠ l) → ∀ c, ∀ᶠ y in 𝓝 z.point, wirtBar c (fun y => z.sheet y l) y = 0
  equation : ∀ r, ∀ᶠ y in 𝓝 z.point, Reading.value (.equation r) 0 z.read (z.sheet y) = 0
  regular : c ≤ ‖zeroJacobian symbols A sign p z.read (z.sheet z.point)‖

/-- `N` derivatives of the sheet and of the old raw functions at some labels below a small power of the scale, and those of
the defects of the raw functions below the mass times this power. Source: `04-calculus.tex:59–71,95–127`. -/
structure Good (z : SheetPoint symbols A sign p) (t : Finset (OldItem m q)) (N : ℕ) : Prop where
  far : (N : ℝ) ≤ z.scale
  sheet : ∀ l s, ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
    ‖complexIndependentJet w (slotD s fun y => z.sheet y l) z.point‖ ≤ Real.exp (z.scale / (N + 1))
  smooth : ∀ s ν, OldItem.raw s ν ∈ t → Source.At p.val s → ν ∈ readLabels symbols A clean sign s p.val →
    SmoothAt (Reading.value s (prefixOf p ν) z.read) (z.sheet z.point)
  raw : ∀ s ν, OldItem.raw s ν ∈ t → Source.At p.val s → ν ∈ readLabels symbols A clean sign s p.val →
    ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
      ‖complexIndependentJet w (Reading.value s (prefixOf p ν) z.read) (z.sheet z.point)‖ ≤ Real.exp (z.scale / (N + 1))
  defect : ∀ s ν, OldItem.raw s ν ∈ t → Source.At p.val s → ν ∈ readLabels symbols A clean sign s p.val →
    ∀ l, ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
      ‖complexIndependentJet w (wirtBar l (Reading.value s (prefixOf p ν) z.read)) (z.sheet z.point)‖ ≤
        z.mass * Real.exp (z.scale / (N + 1))

variable {clean} {z : SheetPoint symbols A sign p} {t t' : Finset (OldItem m q)} {N N' : ℕ}

theorem Good.scale_nonneg (h : z.Good clean t N) : 0 ≤ z.scale := (Nat.cast_nonneg N).trans h.far

theorem Good.power (h : z.Good clean t N) (le : N' ≤ N) : Real.exp (z.scale / (N + 1)) ≤ Real.exp (z.scale / (N' + 1)) := by
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_left h.scale_nonneg (by positivity) ?_)
  have : (N' : ℝ) ≤ N := by exact_mod_cast le
  linarith

theorem Good.mono (h : z.Good clean t N) (z0 : 0 < z.mass) (sub : t' ≤ t) (le : N' ≤ N) : z.Good clean t' N' where
  far := le_trans (by exact_mod_cast le) h.far
  sheet l s w hw := (h.sheet l s w (hw.trans le)).trans (h.power le)
  smooth s ν hs := h.smooth s ν (sub hs)
  raw s ν hs a b w hw := (h.raw s ν (sub hs) a b w (hw.trans le)).trans (h.power le)
  defect s ν hs a b l w hw := (h.defect s ν (sub hs) a b l w (hw.trans le)).trans
    (mul_le_mul_of_nonneg_left (h.power le) z0.le)

variable (clean)

/-- The points which are good at some labels with more and more derivatives. Source: `04-calculus.tex:46–77`. -/
def goodFilter (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (sign : Bool)
    (p : Fin (m + 1)) (c : ℝ) (t : Finset (OldItem m q)) : Filter (SheetPoint symbols A sign p) :=
  ⨅ N : ℕ, 𝓟 {z | z.Exact c ∧ z.Good clean t N}

theorem eventually_good (c : ℝ) (t : Finset (OldItem m q)) (N : ℕ) :
    ∀ᶠ z in goodFilter clean symbols A sign p c t, z.Exact c ∧ z.Good clean t N :=
  mem_iInf_of_mem N (mem_principal_self _)

variable {clean}

/-- A property along the filter holds at all points which are good with enough derivatives. -/
theorem exists_of_good {c : ℝ} {φ : SheetPoint symbols A sign p → Prop}
    (h : ∀ᶠ z in goodFilter clean symbols A sign p c t, φ z) : ∃ N, ∀ z, z.Exact c → z.Good clean t N → φ z := by
  have directed : Directed (· ≥ ·) fun N : ℕ => 𝓟 {z : SheetPoint symbols A sign p | z.Exact c ∧ z.Good clean t N} :=
    directed_of_isDirected_le fun N N' le => principal_mono.mpr fun z hz => ⟨hz.1, hz.2.mono hz.1.mass_pos le_rfl le⟩
  obtain ⟨N, hN⟩ := (mem_iInf_of_directed directed _).mp h
  exact ⟨N, fun z a b => hN ⟨a, b⟩⟩

theorem good_stages (c : ℝ) : Stages (goodFilter clean symbols A sign p c) SheetPoint.scale where
  anti _ _ le := iInf_mono fun N => principal_mono.mpr fun _ hz => ⟨hz.1, hz.2.mono hz.1.mass_pos le le_rfl⟩
  first_large := tendsto_atTop.mpr fun T => by
    obtain ⟨N, hN⟩ := exists_nat_ge T
    exact (eventually_good clean c ⊥ N).mono fun z hz => hN.trans hz.2.far

/-- Derivatives below every small power of the scale give order zero. -/
theorem good_order {c : ℝ} {e : ℕ} {v : SheetPoint symbols A sign p → ComplexSpace e → ℂ} {Y : SheetPoint symbols A sign p → ComplexSpace e}
    (smooth : ∀ z, z.Exact c → z.Good clean t 0 → SmoothAt (v z) (Y z))
    (bound : ∀ z N, z.Exact c → z.Good clean t N → ∀ w : List (ComplexDerivativeSlot e), w.length ≤ N →
      ‖complexIndependentJet w (v z) (Y z)‖ ≤ Real.exp (z.scale / (N + 1))) (N : ℕ) :
    JetOrder (goodFilter clean symbols A sign p c t) SheetPoint.scale Y N 0 v where
  smooth := (eventually_good clean c t 0).mono fun z hz => smooth z hz.1 hz.2
  word w hw M lt := by
    obtain ⟨N', hN'⟩ := exists_nat_ge (1 / -M)
    have M0 : 0 < -M := neg_pos.mpr lt
    refine (eventually_good clean c t (max N N')).mono fun z hz => (bound z _ hz.1 hz.2 w (hw.trans (le_max_left _ _))).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have big : 1 / -M ≤ (max N N' : ℕ) + 1 := by
      have : (N' : ℝ) ≤ (max N N' : ℕ) := by exact_mod_cast le_max_right N N'
      linarith
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ M0] at big
    have := mul_le_mul_of_nonneg_left big hz.2.scale_nonneg
    linarith

end SheetPoint

/-! ### The re-expanded raw functions -/

section Series

variable {c : ℝ}

/-- The sheets of the good points. -/
theorem good_sheets (c : ℝ) : TameMap (SheetPoint.goodFilter clean symbols A sign p c) SheetPoint.scale SheetPoint.point SheetPoint.sheet where
  smooth := (SheetPoint.eventually_good clean c ⊥ 0).mono fun _ hz => hz.1.smooth
  tame l s N := SheetPoint.good_order (fun z a _ => (a.smooth l).slotD s) (fun z N _ g w hw => g.sheet l s w hw) N

/-- The functions of a depth which are bounded at the good points. Source: `04-calculus.tex:943–966`. -/
def goodRing (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (sign : Bool)
    (p : Fin (m + 1)) (c : ℝ) : Subring (Readings (sourceAtlas symbols A) sign p) :=
  (boundedRing (SheetPoint.good_stages (clean := clean) c) SheetPoint.mass fun z : SheetPoint symbols A sign p => z.sheet z.point).comap
    (along SheetPoint.read)

theorem goodRing_value {s : Source m q} (hs : Source.At p.val s) {ν : FlagExponent m}
    (hν : ν ∈ readLabels symbols A clean sign s p.val) :
    Reading.value s (prefixOf p ν) ∈ goodRing clean symbols A sign p c := by
  have own : OldItem.raw s ν ∈ ({.raw s ν} : Finset (OldItem m q)) := Finset.mem_singleton_self _
  refine ⟨⟨{.raw s ν}, SheetPoint.good_order (fun z _ g => g.smooth s ν own hs hν) fun z N _ g w hw => g.raw s ν own hs hν w hw⟩,
    fun l => ⟨{.raw s ν}, SheetPoint.good_order (fun z _ g => contDiffAt_const.mul ((g.smooth s ν own hs hν).wirtBar l))
      fun z N a g w hw => ?_⟩⟩
  have h := (jet_const_mul ((g.smooth s ν own hs hν).wirtBar l) ((z.mass : ℂ))⁻¹ w).self_of_nhds
  refine (congrArg norm h).trans_le ?_
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg a.mass_pos.le, inv_mul_le_iff₀ a.mass_pos]
  exact g.defect s ν own hs hν l w hw

theorem goodRing_raw {s : Source m q} (hs : Source.At p.val s) :
    rawArray (sourceAtlas symbols A) sign p s (sourceLabels clean s) ∈ coefficientSubring m (goodRing clean symbols A sign p c) :=
  rawArray_coefficient _ fun _ hν => goodRing_value clean hs hν

theorem goodRing_scalar (a : ℂ) : (fun _ _ => a : Readings (sourceAtlas symbols A) sign p) ∈ goodRing clean symbols A sign p c :=
  Bounded.const (SheetPoint.good_stages c) a

theorem goodRing_deriv (i : Fin q) (f : Readings (sourceAtlas symbols A) sign p) (h : f ∈ goodRing clean symbols A sign p c) :
    (openRules symbols A sign p).deriv i f ∈ goodRing clean symbols A sign p c := Bounded.wirt (SheetPoint.good_stages c) h _

theorem goodRing_symbol (i : Fin m) (l : Fin q) :
    (openRules symbols A sign p).symbol i l ∈ coefficientSubring m (goodRing clean symbols A sign p c) :=
  openRules_symbol_mem symbols A sign p _ (fun a => constantHom_mem_coefficient (goodRing_scalar clean a))
    (fun i l im hi => goodRing_raw clean (s := .symbol i l im) hi) i l

theorem goodRing_jacobian : zeroJacobian symbols A sign p ∈ goodRing clean symbols A sign p c :=
  det_mem _ fun _ l => goodRing_deriv clean l _ (goodRing_raw clean (s := .equation _) trivial 0)

theorem goodRing_reciprocal (c0 : 0 < c) :
    (fun ρ x => (zeroJacobian symbols A sign p ρ x)⁻¹) ∈ goodRing clean symbols A sign p c :=
  Bounded.inv (SheetPoint.good_stages c) (goodRing_jacobian clean) c0 ((SheetPoint.eventually_good clean c ⊥ 0).mono fun _ hz => hz.1.regular)

theorem goodRing_closed (c0 : 0 < c) (d : ℕ) :
    Closed (rawRules symbols A sign p) d (coefficientSubring m (goodRing clean symbols A sign p c)) :=
  closed_coefficient _ _ (goodRing_scalar clean) (goodRing_deriv clean) (goodRing_symbol clean)
    (fun r => goodRing_raw clean (s := .equation r) trivial) (goodRing_reciprocal clean c0) d

/-- The re-expanded raw functions are bounded at the good points. Source: `04-calculus.tex:1018–1049`. -/
theorem series_good (c0 : 0 < c) (α : Space p.val) : seriesValue symbols A clean sign p α ∈ goodRing clean symbols A sign p c :=
  (goodRing_closed clean c0 p.val).run _ 0 p.val (by simp) (goodRing_raw clean (s := .main) trivial) 0

/-- The defects of the sheets at the good points. Source: `04-calculus.tex:943–977`. -/
theorem sheet_defects_at (c0 : 0 < c) {I : Type} [SemilatticeSup I] [OrderBot I]
    (index : I → Finset (OldItem m q))
    (Q : Stages (fun i => SheetPoint.goodFilter clean symbols A sign p c (index i)) SheetPoint.scale)
    (tame : TameMap (fun i => SheetPoint.goodFilter clean symbols A sign p c (index i))
      SheetPoint.scale SheetPoint.point SheetPoint.sheet)
    (equation : ∀ r, along SheetPoint.read (((openRules symbols A sign p).equation r).coeff 0) ∈
      boundedRing Q SheetPoint.mass (fun z => z.sheet z.point))
    (i : Fin (n + k)) (l : Fin ((n + q) + k)) :
    MassOrder (fun i => SheetPoint.goodFilter clean symbols A sign p c (index i)) SheetPoint.scale SheetPoint.mass SheetPoint.point
      fun z => wirtBar i fun y => z.sheet y l := by
  have inj : Function.Injective (unknownCoordinate n k (q := q)) := fun r s h => by
    simpa [unknownCoordinate] using h
  let K : Fin q → SheetPoint symbols A sign p → ComplexSpace ((n + q) + k) → ℂ := fun r => along SheetPoint.read (Reading.value (.equation r) 0)
  have coefficient (r : Fin q) : ((openRules symbols A sign p).equation r).coeff 0 = Reading.value (.equation r) 0 := by
    have := rawArray_of_mem (At := sourceAtlas symbols A) (sign := sign) (p := p) (s := .equation r) (L := nonnegExponents m)
      ⟨zero_reached _ _ _, (nonnegExponents m).zero_mem⟩
    rwa [prefixOf_zero] at this
  have hK (r : Fin q) : K r ∈ boundedRing Q SheetPoint.mass
      fun z : SheetPoint symbols A sign p => z.sheet z.point := by
    have read := equation r
    rw [coefficient r] at read
    exact read
  have det : Matrix.det (fun r s => fun z => wirt (unknownCoordinate n k s) (K r z)) =
      along SheetPoint.read (zeroJacobian symbols A sign p) := by
    refine Eq.trans ?_ ((along SheetPoint.read).map_det (Matrix.of fun r l =>
      (openRules symbols A sign p).deriv l (((openRules symbols A sign p).equation r).coeff 0))).symm
    refine congrArg Matrix.det (funext fun r => funext fun s => funext fun z => ?_)
    change wirt _ (K r z) = wirt _ (((openRules symbols A sign p).equation r).coeff 0 z.read)
    rw [coefficient]
    rfl
  have base := SheetPoint.eventually_good (symbols := symbols) (A := A) (sign := sign) (p := p) clean c (index ⊥) 0
  exact TameMap.solved_defects Q tame inj hK
    (base.mono fun _ hz => hz.1.equation) (base.mono fun _ hz => hz.1.base) c0 (base.mono fun z hz => by
      rw [det]
      exact hz.1.regular) i l

/-- The defects of the sheets at the good points. Source: `04-calculus.tex:943–977`. -/
theorem sheet_defects (c0 : 0 < c) (i : Fin (n + k)) (l : Fin ((n + q) + k)) :
    MassOrder (SheetPoint.goodFilter clean symbols A sign p c) SheetPoint.scale SheetPoint.mass SheetPoint.point
      fun z => wirtBar i fun y => z.sheet y l :=
  sheet_defects_at clean c0 id (SheetPoint.good_stages c) (good_sheets clean c)
    (fun r => goodRing_raw clean (s := .equation r) trivial 0) i l

/-- Finitely many old labels, and then for every number of derivatives a number of derivatives at them, bound a function of the
depth on the sheet with its defects. Source: `03-separation.tex:91–112`; `04-calculus.tex:59–71,95–127,943–977`. -/
theorem exists_sheet_bounds_at (c0 : 0 < c) {I : Type} [SemilatticeSup I] [OrderBot I]
    (index : I → Finset (OldItem m q))
    (Q : Stages (fun i => SheetPoint.goodFilter clean symbols A sign p c (index i)) SheetPoint.scale)
    (tame : TameMap (fun i => SheetPoint.goodFilter clean symbols A sign p c (index i))
      SheetPoint.scale SheetPoint.point SheetPoint.sheet)
    (equation : ∀ r, along SheetPoint.read (((openRules symbols A sign p).equation r).coeff 0) ∈
      boundedRing Q SheetPoint.mass (fun z => z.sheet z.point))
    {f : Readings (sourceAtlas symbols A) sign p}
    (hf : along SheetPoint.read f ∈ boundedRing Q SheetPoint.mass (fun z => z.sheet z.point)) :
    ∃ t : I, ∀ N, ∃ N', ∀ z : SheetPoint symbols A sign p, z.Exact c → z.Good clean (index t) N' →
      SmoothAt (fun y => f z.read (z.sheet y)) z.point ∧ ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        ‖complexIndependentJet w (fun y => f z.read (z.sheet y)) z.point‖ ≤ Real.exp z.scale ∧
          ∀ i, ‖complexIndependentJet w (wirtBar i fun y => f z.read (z.sheet y)) z.point‖ ≤ z.mass * Real.exp z.scale := by
  obtain ⟨⟨t, size⟩, defects⟩ := tame.comp_bounded Q hf (sheet_defects_at clean c0 index Q tame equation)
  obtain ⟨t', defects⟩ := Order.common Q Finset.univ (M := fun _ : Fin (n + k) => 0) fun i _ => defects i
  refine ⟨t ⊔ t', fun N => ?_⟩
  have first := (Order.later Q le_sup_left (size N) : JetOrder (SheetPoint.goodFilter clean symbols A sign p c (index (t ⊔ t'))) _ _ _ _ _)
  have second (i : Fin (n + k)) := Order.later Q (t' := t ⊔ t') le_sup_right (defects i (Finset.mem_univ i) N)
  have all := first.smooth.and ((first.small (neg_lt_zero.mpr one_pos)).and
    (eventually_all.mpr fun i => (second i).small (neg_lt_zero.mpr one_pos)))
  obtain ⟨N', h⟩ := SheetPoint.exists_of_good all
  refine ⟨N', fun z exact good => ?_⟩
  obtain ⟨smooth, value, defect⟩ := h z exact good
  have one : Real.exp (- -1 * z.scale) = Real.exp z.scale := by rw [neg_neg, one_mul]
  refine ⟨smooth, fun w hw => ⟨?_, fun i => ?_⟩⟩
  · exact (value w hw).2.trans_eq one
  · have h := (defect i w hw).2
    have move := (jet_const_mul (SmoothAt.wirtBar smooth i) ((z.mass : ℂ))⁻¹ w).self_of_nhds
    replace h := (congrArg norm move).symm.trans_le h
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg exact.mass_pos.le, inv_mul_le_iff₀ exact.mass_pos, one] at h
    exact h

/-- Finitely many old labels, and then for every number of derivatives a number of derivatives at them, bound a function of the
depth on the sheet with its defects. Source: `03-separation.tex:91–112`; `04-calculus.tex:59–71,95–127,943–977`. -/
theorem exists_sheet_bounds (c0 : 0 < c) {f : Readings (sourceAtlas symbols A) sign p} (hf : f ∈ goodRing clean symbols A sign p c) :
    ∃ t : Finset (OldItem m q), ∀ N, ∃ N', ∀ z : SheetPoint symbols A sign p, z.Exact c → z.Good clean t N' →
      SmoothAt (fun y => f z.read (z.sheet y)) z.point ∧ ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        ‖complexIndependentJet w (fun y => f z.read (z.sheet y)) z.point‖ ≤ Real.exp z.scale ∧
          ∀ i, ‖complexIndependentJet w (wirtBar i fun y => f z.read (z.sheet y)) z.point‖ ≤ z.mass * Real.exp z.scale :=
  exists_sheet_bounds_at clean c0 id (SheetPoint.good_stages c) (good_sheets clean c)
    (fun r => goodRing_raw clean (s := .equation r) trivial 0) hf

#print axioms sheet_defects_at
#print axioms exists_sheet_bounds_at

end Series

#print axioms TameMap.solved_defects
#print axioms series_good
#print axioms exists_sheet_bounds

end Hilbert16.CleanRoom.Series
