import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedCoefficients
/-! # Coefficient functions preserved by band-series operations -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- The data used by the analytic estimates of a band series. -/
structure SameFunctions (x y : TailSeries C D i hi) : Prop where
  support : x.support = y.support
  coefficient : ∀ a, (x.coef a).fn = (y.coef a).fn

namespace SameFunctions

protected theorem refl (x : TailSeries C D i hi) : SameFunctions x x := ⟨rfl, fun _ => rfl⟩

protected theorem symm {x y : TailSeries C D i hi} (h : SameFunctions x y) :
    SameFunctions y x := ⟨h.support.symm, fun a => (h.coefficient a).symm⟩

protected theorem trans {x y z : TailSeries C D i hi}
    (h : SameFunctions x y) (h' : SameFunctions y z) : SameFunctions x z :=
  ⟨h.support.trans h'.support, fun a => (h.coefficient a).trans (h'.coefficient a)⟩

theorem positive {x y : TailSeries C D i hi} (h : SameFunctions x y)
    (hx : x.Positive) : y.Positive := by
  intro a ha
  exact hx a (h.support.symm ▸ ha)

theorem add {x x' y y' : TailSeries C D i hi}
    (hx : SameFunctions x x') (hy : SameFunctions y y') :
    SameFunctions (TailSeries.add x y) (TailSeries.add x' y') := by
  refine ⟨congrArg₂ (· ∪ ·) hx.support hy.support, ?_⟩
  intro a
  change (fun sign => liftedAdd ((x.coef a).fn sign) ((y.coef a).fn sign)) =
    (fun sign => liftedAdd ((x'.coef a).fn sign) ((y'.coef a).fn sign))
  rw [hx.coefficient, hy.coefficient]

theorem listSum {α : Type*} (xs : List α)
    (f g : α → TailSeries C D i hi) (h : ∀ a ∈ xs, SameFunctions (f a) (g a)) :
    SameFunctions (TailSeries.listSum C D i hi (xs.map f))
      (TailSeries.listSum C D i hi (xs.map g)) := by
  induction xs with
  | nil => exact .refl _
  | cons a xs ih =>
    exact (h a (List.mem_cons_self ..)).add
      (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem later {x y : CoefTail C D ⟨i.val + 1, hi⟩ 0} (h : x.fn = y.fn) :
    SameFunctions (TailSeries.later (i := i) x) (TailSeries.later (i := i) y) := by
  classical
  refine ⟨rfl, fun a => ?_⟩
  by_cases ha : a = 0
  · simp only [TailSeries.later, dif_pos ha, CoefTail.cast_fn, h]
  · simp only [TailSeries.later, dif_neg ha]

theorem posPart {x y : TailSeries C D i hi} (h : SameFunctions x y) :
    SameFunctions x.posPart y.posPart := by
  classical
  refine ⟨congrArg (· \ {0}) h.support, fun a => ?_⟩
  by_cases ha : a = 0
  · simp only [TailSeries.posPart, if_pos ha]
  · simp only [TailSeries.posPart, if_neg ha, h.coefficient]

theorem mul {x x' y y' : TailSeries C D i hi}
    (hx : SameFunctions x x') (hy : SameFunctions y y')
    {control : x.ProductControl y} {control' : x'.ProductControl y'} :
    SameFunctions (TailSeries.mul x y control) (TailSeries.mul x' y' control') := by
  classical
  refine ⟨congrArg₂ (Set.image2 (· + ·)) hx.support hy.support, fun a => ?_⟩
  have hp : TailSeries.pairs x y a = TailSeries.pairs x' y' a := by
    simp only [TailSeries.pairs, hx.support, hy.support]
  have hf : (TailSeries.pairs_finite x y a).toFinset =
      (TailSeries.pairs_finite x' y' a).toFinset := Set.Finite.toFinset_inj.mpr hp
  unfold TailSeries.mul
  dsimp only
  rw [coefSum_attach_fn _ _
    (fun q sign => liftedMul ((x.coef q.1).fn sign) ((y.coef q.2).fn sign))
    (fun q => by rw [CoefTail.cast_fn]; rfl)]
  rw [coefSum_attach_fn _ _
    (fun q sign => liftedMul ((x'.coef q.1).fn sign) ((y'.coef q.2).fn sign))
    (fun q => by rw [CoefTail.cast_fn]; rfl)]
  rw [hf]
  congr 1
  apply List.map_congr_left
  intro q _
  rw [hx.coefficient, hy.coefficient]

theorem scale (c : ℂ) {x y : TailSeries C D i hi} (h : SameFunctions x y) :
    SameFunctions (TailSeries.scale c x) (TailSeries.scale c y) := by
  classical
  refine ⟨h.support, fun a => ?_⟩
  by_cases ha : a ∈ x.support
  · have hb : a ∈ y.support := h.support ▸ ha
    simp only [TailSeries.scale, dif_pos ha, dif_pos hb, CoefTail.cast_fn]
    change (fun sign => liftedMul (liftedConstant Tag (n + k) c) ((x.coef a).fn sign)) =
      (fun sign => liftedMul (liftedConstant Tag (n + k) c) ((y.coef a).fn sign))
    rw [h.coefficient]
  · have hb : a ∉ y.support := h.support ▸ ha
    simp only [TailSeries.scale, dif_neg ha, dif_neg hb]

theorem euler {x y : TailSeries C D i hi} (h : SameFunctions x y) :
    SameFunctions x.euler y.euler := by
  classical
  refine ⟨congrArg (· \ {0}) h.support, fun a => ?_⟩
  by_cases ha : a ∈ x.support \ {0}
  · have hb : a ∈ y.support \ {0} := by simpa only [h.support] using ha
    simp only [TailSeries.euler, dif_pos ha, dif_pos hb, CoefTail.cast_fn]
    change (fun sign => liftedMul (liftedConstant Tag (n + k) (a : ℂ))
      ((x.coef a).fn sign)) =
      (fun sign => liftedMul (liftedConstant Tag (n + k) (a : ℂ)) ((y.coef a).fn sign))
    rw [h.coefficient]
  · have hb : a ∉ y.support \ {0} := by simpa only [h.support] using ha
    simp only [TailSeries.euler, dif_neg ha, dif_neg hb]

/-- The factor estimates enable the two products without changing their
coefficient functions. Source: 04-calculus.tex:245–313,407–429. -/
theorem pow {x y : TailSeries C D i hi} (h : SameFunctions x y) (d : ℕ)
    (px : x.PowerControl d) (py : y.PowerControl d) :
    SameFunctions (TailSeries.pow x d px) (TailSeries.pow y d py) := by
  induction d with
  | zero => exact .refl _
  | succ d ih =>
    rw [TailSeries.pow_succ, TailSeries.pow_succ]
    exact (ih px.1 py.1).mul h (control := px.2 px.1) (control' := py.2 py.1)

theorem locSum (s t : ℕ → TailSeries C D i hi) (h : ∀ d, SameFunctions (s d) (t d))
    (δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ d a, a ∈ (s d).support → d * δ ≤ a)
    (ht : ∀ d a, a ∈ (t d).support → d * δ ≤ a) :
    SameFunctions (TailSeries.locSum s δ hδ hs) (TailSeries.locSum t δ hδ ht) := by
  refine ⟨?_, fun a => ?_⟩
  · change (⋃ d, (s d).support) = ⋃ d, (t d).support
    simp only [fun d => (h d).support]
  · exact coefSum_fn_congr _ _ _ (fun d _ => (h d).coefficient a)

/-- Equal cutoffs give the same finite coefficient functions. -/
theorem locSum_eq (s t : ℕ → TailSeries C D i hi) (h : ∀ d, SameFunctions (s d) (t d))
    (δ δ' : ℝ) (hδ : 0 < δ) (hδ' : 0 < δ')
    (hs : ∀ d a, a ∈ (s d).support → d * δ ≤ a)
    (ht : ∀ d a, a ∈ (t d).support → d * δ' ≤ a) (hd : δ = δ') :
    SameFunctions (TailSeries.locSum s δ hδ hs) (TailSeries.locSum t δ' hδ' ht) := by
  subst δ'
  exact locSum s t h δ hδ hs ht

/-- The lower bound chosen inside a positive series only reads its support. -/
theorem lower_eq {x y : TailSeries C D i hi} (h : SameFunctions x y)
    (hx : x.Positive) (hy : y.Positive) :
    (x.exists_lower hx).choose = (y.exists_lower hy).choose := by
  congr 1
  funext δ
  rw [h.support]

theorem geom {x y : TailSeries C D i hi} (h : SameFunctions x y)
    (hx : x.Positive) (hy : y.Positive)
    {px : ∀ n, x.PowerControl n} {py : ∀ n, y.PowerControl n} :
    SameFunctions (TailSeries.geom x hx px) (TailSeries.geom y hy py) := by
  unfold TailSeries.geom
  exact locSum_eq _ _ (fun d => h.pow d (px d) (py d)) _ _ _ _ _ _ (h.lower_eq hx hy)

theorem exp {x y : TailSeries C D i hi} (h : SameFunctions x y)
    (hx : x.Positive) (hy : y.Positive)
    {px : ∀ n, x.PowerControl n} {py : ∀ n, y.PowerControl n} :
    SameFunctions (TailSeries.exp x hx px) (TailSeries.exp y hy py) := by
  unfold TailSeries.exp
  exact locSum_eq _ _ (fun d => (h.pow d (px d) (py d)).scale _) _ _ _ _ _ _ (h.lower_eq hx hy)

end SameFunctions

end Hilbert16.RetestCompatibility.DerivativePassive
