import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.ArrayExpansion
import Hilbert16.CleanRoom.Calculus.ArrayExpansionRules
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SheetExpansion
import Hilbert16.CleanRoom.Calculus.StagedOrder
/-! # The filtered ring of the old chart at the inner sheet

Families of functions of the old chart with an order along a family of points form a filtered ring with the extracted
symbol, and the complex derivative in one coordinate is a derivation of it. The families of order zero on the segments
between two sheets, with anti-Cauchy–Riemann derivatives of every order, form a ring which has the reciprocals of its
members with a lower bound.
Source: `04-calculus.tex:101–109,356–402,943–966,1009–1031`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {I : Type*} {d e q : ℕ}

theorem wirt_mul {f g : ComplexSpace e → ℂ} {x : ComplexSpace e} (hf : SmoothAt f x) (hg : SmoothAt g x) (c : Fin e) :
    wirt c (f * g) =ᶠ[𝓝 x] wirt c f * g + f * wirt c g := by
  filter_upwards [slotD_mul hf hg (c, false), slotD_mul hf hg (c, true)] with y h1 h2
  simp only [wirt, h1, h2, Pi.add_apply, Pi.mul_apply]
  ring

theorem wirtBar_mul {f g : ComplexSpace e → ℂ} {x : ComplexSpace e} (hf : SmoothAt f x) (hg : SmoothAt g x) (c : Fin e) :
    wirtBar c (f * g) =ᶠ[𝓝 x] wirtBar c f * g + f * wirtBar c g := by
  filter_upwards [slotD_mul hf hg (c, false), slotD_mul hf hg (c, true)] with y h1 h2
  simp only [wirtBar, h1, h2, Pi.add_apply, Pi.mul_apply]
  ring

theorem wirt_add {f g : ComplexSpace e → ℂ} {x : ComplexSpace e} (hf : SmoothAt f x) (hg : SmoothAt g x) (c : Fin e) :
    wirt c (f + g) =ᶠ[𝓝 x] wirt c f + wirt c g := by
  filter_upwards [slotD_add hf hg (c, false), slotD_add hf hg (c, true)] with y h1 h2
  simp only [wirt, h1, h2, Pi.add_apply]
  ring

theorem wirtBar_add {f g : ComplexSpace e → ℂ} {x : ComplexSpace e} (hf : SmoothAt f x) (hg : SmoothAt g x) (c : Fin e) :
    wirtBar c (f + g) =ᶠ[𝓝 x] wirtBar c f + wirtBar c g := by
  filter_upwards [slotD_add hf hg (c, false), slotD_add hf hg (c, true)] with y h1 h2
  simp only [wirtBar, h1, h2, Pi.add_apply]
  ring

theorem wirt_const (c : Fin e) (a : ℂ) : wirt c (fun _ => a) = 0 := by
  funext y
  simp only [wirt, slotD_const, Pi.zero_apply, mul_zero, sub_zero]

theorem wirtBar_const (c : Fin e) (a : ℂ) : wirtBar c (fun _ => a) = 0 := by
  funext y
  simp only [wirtBar, slotD_const, Pi.zero_apply, mul_zero, add_zero]

theorem wirt_zero (c : Fin e) : wirt c (0 : ComplexSpace e → ℂ) = 0 := wirt_const c 0

theorem wirtBar_neg (c : Fin e) (f : ComplexSpace e → ℂ) : wirtBar c (-f) = -wirtBar c f := by
  funext y
  simp only [wirtBar, slotD_neg, Pi.neg_apply]
  ring

theorem SmoothAt.inv' {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) (nz : f x ≠ 0) :
    SmoothAt (fun y => (f y)⁻¹) x := ContDiffAt.inv h nz

theorem slotD_inv {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) (nz : f x ≠ 0)
    (s : ComplexDerivativeSlot d) :
    slotD s (fun y => (f y)⁻¹) =ᶠ[𝓝 x] -(slotD s f * ((fun y => (f y)⁻¹) * fun y => (f y)⁻¹)) := by
  have one : slotD s ((fun y => (f y)⁻¹) * f) =ᶠ[𝓝 x] 0 := by
    have unit : (fun y => (f y)⁻¹) * f =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
      filter_upwards [h.continuousAt.eventually_ne nz] with y hy
      exact inv_mul_cancel₀ hy
    refine (slotD_congr unit s).trans (Eventually.of_forall fun y => ?_)
    rw [slotD_const]
  filter_upwards [one, slotD_mul (h.inv' nz) h s, h.continuousAt.eventually_ne nz] with y h1 h2 hy
  rw [h1] at h2
  simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, Pi.neg_apply] at h2 ⊢
  field_simp at h2 ⊢
  linear_combination -h2

theorem wirtBar_inv {f : ComplexSpace e → ℂ} {x : ComplexSpace e} (h : SmoothAt f x) (nz : f x ≠ 0) (c : Fin e) :
    wirtBar c (fun y => (f y)⁻¹) =ᶠ[𝓝 x] -(wirtBar c f * ((fun y => (f y)⁻¹) * fun y => (f y)⁻¹)) := by
  filter_upwards [slotD_inv h nz (c, false), slotD_inv h nz (c, true)] with y h1 h2
  simp only [wirtBar, h1, h2, Pi.neg_apply, Pi.mul_apply]
  ring

variable {H : Filter I} {Λ : I → ℝ}

/-- The reciprocal of a family of order zero with a lower bound. Source: `04-calculus.tex:968–977`. -/
theorem JetOrder.inv (large : Tendsto Λ H atTop) {X : I → ComplexSpace d} {N : ℕ} {u : I → ComplexSpace d → ℂ}
    (h : JetOrder H Λ X N 0 u) {c : ℝ} (c0 : 0 < c) (low : ∀ᶠ i in H, c ≤ ‖u i (X i)‖) :
    JetOrder H Λ X N 0 fun i y => (u i y)⁻¹ := by
  have nz : ∀ᶠ i in H, u i (X i) ≠ 0 := low.mono fun i hi z => by
    rw [z, norm_zero] at hi
    exact absurd hi (not_le.mpr c0)
  have base : JetOrder H Λ X 0 0 fun i y => (u i y)⁻¹ := by
    refine .base (by filter_upwards [h.smooth, nz] with i a b using a.inv' b) fun L hL => ?_
    filter_upwards [low, absorb large c⁻¹ hL] with i a b
    rw [norm_inv]
    refine (inv_anti₀ c0 a).trans (le_trans ?_ b)
    simp
  induction N with
  | zero => exact base
  | succ N ih =>
    refine .step base fun s => ?_
    have low' := ih h.weaken
    have := ((h.slot s).mul large (low'.mul large low')).neg
    rw [zero_add, zero_add] at this
    refine this.congr ?_
    filter_upwards [h.smooth, nz] with i a b
    exact (slotD_inv a b s).symm

/-! ### The filtered ring at a family of points -/

variable {T : Type*} [SemilatticeSup T] [OrderBot T] {H : T → Filter I} {Y : I → ComplexSpace e}

/-- The reciprocal of a family of order zero with a lower bound, at one stage. Source: `04-calculus.tex:968–977`. -/
theorem Order.inv (Q : Stages H Λ) {u : I → ComplexSpace e → ℂ} (h : Order H Λ Y 0 u) {c : ℝ} (c0 : 0 < c)
    (low : ∀ᶠ i in H ⊥, c ≤ ‖u i (Y i)‖) : Order H Λ Y 0 fun i y => (u i y)⁻¹ := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, fun N => (h N).inv (Q.large t) c0 (Q.first low t)⟩

/-- The families of functions with an order at a family of points, with an extracted symbol.
Source: `04-calculus.tex:101–109,1006–1017`. -/
def chartRing (Q : Stages H Λ) (rate : I → ComplexSpace e → ℂ) (tame : ∀ N, JetOrder (H ⊥) Λ Y N 0 rate)
    (value : ∀ᶠ i in H ⊥, (rate i (Y i)).re = Λ i) : ScaleRing (I → ComplexSpace e → ℂ) where
  order M :=
    { carrier := {u | Order H Λ Y M u}
      add_mem' := fun ha hb => ha.add Q hb
      zero_mem' := Order.zero M
      neg_mem' := fun ha => ha.neg }
  anti le _ h := h.mono le
  mul_mem ha hb := ha.mul Q hb
  scalar := constantFn I e
  scalar_mem _ := .first fun N => JetOrder.bounded Q.first_large N (Eventually.of_forall fun _ => le_rfl)
  symbol a i x := Complex.exp (-(a : ℂ) * rate i x)
  symbol_mem a := .first fun N => (tame N).exp Q.first_large value a
  symbol_zero := by
    funext i x
    simp
  symbol_add a b := by
    funext i x
    simp only [Pi.mul_apply, ← Complex.exp_add]
    congr 1
    push_cast
    ring

section Chart

variable (Q : Stages H Λ) (rate : I → ComplexSpace e → ℂ) (tame : ∀ N, JetOrder (H ⊥) Λ Y N 0 rate)
  (value : ∀ᶠ i in H ⊥, (rate i (Y i)).re = Λ i)

theorem mem_chartRing {M : ℝ} {u : I → ComplexSpace e → ℂ} :
    u ∈ (chartRing Q rate tame value).order M ↔ Order H Λ Y M u := Iff.rfl

theorem chart_null {u : I → ComplexSpace e → ℂ} {t : T} (h : ∀ᶠ i in H t, u i =ᶠ[𝓝 (Y i)] 0) :
    u ∈ (chartRing Q rate tame value).null :=
  (ScaleRing.mem_null _).mpr fun B => (Order.zero B).congr Q (h.mono fun _ hi => hi.symm)

/-- The complex derivative in one coordinate, with the logarithmic derivative of the symbol.
Source: `04-calculus.tex:356–402`. -/
def chartDeriv (c : Fin e) (lam : I → ComplexSpace e → ℂ)
    (hlam : ∀ᶠ i in H ⊥, ∀ᶠ x in 𝓝 (Y i), wirt c (rate i) x = -lam i x) : ScaleDeriv (chartRing Q rate tame value) where
  map u i := wirt c (u i)
  map_zero := funext fun _ => wirt_zero c
  rate := lam
  order h := h.wirt Q c
  add hx hy := by
    obtain ⟨t, hx⟩ := hx.smooth
    obtain ⟨t', hy⟩ := hy.smooth
    refine chart_null Q rate tame value (t := t ⊔ t') ?_
    filter_upwards [hx.filter_mono (Q.anti le_sup_left), hy.filter_mono (Q.anti le_sup_right)] with i a b
    filter_upwards [wirt_add a b c] with x h
    change wirt c _ x - (wirt c _ x + wirt c _ x) = 0
    rw [show ((_ + _ : I → ComplexSpace e → ℂ) i) = _ + _ from rfl, h, Pi.add_apply, sub_self]
  symbol a u hu := by
    obtain ⟨t, hu⟩ := hu.smooth
    refine chart_null Q rate tame value (t := t) ?_
    filter_upwards [hu, Q.first (tame 0).smooth t, Q.first hlam t] with i a' b h
    have smooth : SmoothAt (fun y => -(a : ℂ) * rate i y) (Y i) := contDiffAt_const.mul b
    have der : wirt c (fun x => Complex.exp (-(a : ℂ) * rate i x)) =ᶠ[𝓝 (Y i)]
        fun x => (a : ℂ) * lam i x * Complex.exp (-(a : ℂ) * rate i x) := by
      have inner (s : ComplexDerivativeSlot e) :
          slotD s (fun y => -(a : ℂ) * rate i y) =ᶠ[𝓝 (Y i)] fun y => -(a : ℂ) * slotD s (rate i) y := by
        have := slotD_combination b (contDiffAt_const (c := (0 : ℂ))) (-(a : ℂ)) 0 s
        simpa using this
      filter_upwards [slotD_exp smooth (c, false), slotD_exp smooth (c, true), inner (c, false), inner (c, true), h]
        with x h1 h2 h3 h4 h5
      simp only [wirt] at h5 ⊢
      rw [h1, h2, Pi.mul_apply, Pi.mul_apply, h3, h4]
      linear_combination (-(a : ℂ) * Complex.exp (-(a : ℂ) * rate i x)) * h5
    filter_upwards [wirt_mul smooth.cexp a' c, der] with x h1 h2
    change wirt c ((fun x => Complex.exp (-(a : ℂ) * rate i x)) * u i) x -
      Complex.exp (-(a : ℂ) * rate i x) * (wirt c (u i) x + (a : ℂ) * lam i x * u i x) = 0
    rw [h1, Pi.add_apply, Pi.mul_apply, Pi.mul_apply, h2]
    ring

end Chart

/-! ### The ring of the segments -/

namespace SheetPair

variable {X : I → ComplexSpace d} {j : Fin q → Fin e} (S : SheetPair H Λ X j)

theorem Tube.mul {u v : I → ComplexSpace e → ℂ} (hu : S.Tube u) (hv : S.Tube v) : S.Tube (u * v) := by
  have Q := S.stages.segments
  refine ⟨?_, fun r => ?_⟩
  · have := hu.1.mul Q hv.1
    rw [zero_add] at this
    exact this
  · obtain ⟨t, a⟩ := hu.1.smooth
    obtain ⟨t', b⟩ := hv.1.smooth
    refine (((hu.2 r).mul_order Q hv.1).add Q (Negligible.order_mul Q hu.1 (hv.2 r))).congr Q (t' := t ⊔ t') ?_
    filter_upwards [a.filter_mono (Q.anti le_sup_left), b.filter_mono (Q.anti le_sup_right)] with p a b
    exact (wirtBar_mul a b (j r)).symm

theorem tube_const (c : ℂ) : S.Tube fun _ _ => c := by
  have Q := S.stages.segments
  refine ⟨.first fun N => JetOrder.bounded Q.first_large N (Eventually.of_forall fun _ => le_rfl), fun r => ?_⟩
  refine Negligible.zero.congr Q (t' := ⊥) (Eventually.of_forall fun p => Eventually.of_forall fun x => ?_)
  rw [wirtBar_const]
  rfl

/-- The families of order zero on the segments, with anti-Cauchy–Riemann derivatives of every order, form a ring.
Source: `04-calculus.tex:943–966`. -/
def tubeRing : Subring (I → ComplexSpace e → ℂ) where
  carrier := {u | S.Tube u}
  one_mem' := S.tube_const 1
  zero_mem' := S.tube_const 0
  mul_mem' h k := h.mul S k
  add_mem' {u v} hu hv := by
    have Q := S.stages.segments
    obtain ⟨t, a⟩ := hu.1.smooth
    obtain ⟨t', b⟩ := hv.1.smooth
    refine ⟨hu.1.add Q hv.1, fun r => ((hu.2 r).add Q (hv.2 r)).congr Q (t' := t ⊔ t') ?_⟩
    filter_upwards [a.filter_mono (Q.anti le_sup_left), b.filter_mono (Q.anti le_sup_right)] with p a b
    exact (wirtBar_add a b (j r)).symm
  neg_mem' {u} hu := by
    refine ⟨hu.1.neg, fun r => (hu.2 r).neg.congr S.stages.segments (t' := ⊥) ?_⟩
    refine Eventually.of_forall fun p => Eventually.of_forall fun x => ?_
    change -wirtBar (j r) (u p.1) x = wirtBar (j r) (-u p.1) x
    rw [wirtBar_neg]
    rfl

theorem Tube.inv {u : I → ComplexSpace e → ℂ} (hu : S.Tube u) {c : ℝ} (c0 : 0 < c)
    (low : ∀ᶠ p in segments (H ⊥), c ≤ ‖u p.1 (segmentPoint S.outer j S.step p.1 p.2 (X p.1))‖) :
    S.Tube fun i x => (u i x)⁻¹ := by
  have Q := S.stages.segments
  have inv : Order (fun t => segments (H t)) (fun p => Λ p.1) (fun p => segmentPoint S.outer j S.step p.1 p.2 (X p.1)) 0
      fun p y => (u p.1 y)⁻¹ := by
    obtain ⟨t, h⟩ := hu.1
    exact ⟨t, fun N => (h N).inv (Q.large t) c0 (Q.first low t)⟩
  refine ⟨inv, fun r => ?_⟩
  obtain ⟨t, smooth⟩ := hu.1.smooth
  refine ((hu.2 r).mul_order Q (inv.mul Q inv)).neg.congr Q (t' := t) ?_
  filter_upwards [smooth, Q.first low t] with p a b
  refine (wirtBar_inv a (fun z => ?_) (j r)).symm
  rw [z, norm_zero] at b
  exact absurd b (not_le.mpr c0)

/-- The filtered ring at the inner sheet. -/
def innerRing : ScaleRing (I → ComplexSpace e → ℂ) :=
  chartRing (Y := fun i => S.inner i (X i)) S.stages S.rate S.rate_tame S.rate_value

theorem Tube.inner_order {u : I → ComplexSpace e → ℂ} (h : S.Tube u) : u ∈ S.innerRing.order 0 := by
  obtain ⟨t, h⟩ := h.1
  exact ⟨t, fun N => S.at_parameter ⟨zero_le_one, le_rfl⟩ (h N)⟩

end SheetPair

#print axioms chartDeriv
#print axioms SheetPair.Tube.inv

end Hilbert16.CleanRoom.Series
