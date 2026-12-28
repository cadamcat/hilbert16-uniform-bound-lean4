import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSeriesReserve
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesEuler
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-! # The reserve of finite coefficients of band series

The installed coefficient operations keep the exponential costs of their
supported input sources. Iteration uses a finite depth at each coefficient.
Source: 04-calculus.tex:245–313,315–385,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

theorem tailSeriesZero_hasReserve : TailSeriesHasReserve (TailSeries.zero C D i hi) :=
  fun _ => coefTailZero_hasReserve

theorem tailSeriesLater_hasReserve (x : CoefTail C D ⟨i.val + 1, hi⟩ 0)
    (hx : CoefTailHasReserve x) : TailSeriesHasReserve (TailSeries.later x) := by
  intro a
  classical
  by_cases ha : a = 0
  · subst a
    simp only [TailSeries.later, dite_true]
    exact coefTailCast_hasReserve (childPrefix_zero i).symm x hx
  · simp only [TailSeries.later, dite_eq_right ha]
    exact coefTailZero_hasReserve

theorem tailSeriesConstant_hasReserve (c : ℂ) :
    TailSeriesHasReserve (TailSeries.constant C D i hi c) :=
  tailSeriesLater_hasReserve (CoefTail.const C D ⟨i.val + 1, hi⟩ 0 c) (coefTailConst_hasReserve c)

theorem tailSeriesListSum_hasReserve (xs : List (TailSeries C D i hi))
    (hxs : ∀ s ∈ xs, TailSeriesHasReserve s) :
    TailSeriesHasReserve (TailSeries.listSum C D i hi xs) := by
  induction xs with
  | nil => exact tailSeriesZero_hasReserve
  | cons s xs ih =>
    exact tailSeriesAdd_hasReserve s (TailSeries.listSum C D i hi xs)
      (hxs s List.mem_cons_self) (ih fun t ht => hxs t (List.mem_cons_of_mem s ht))

theorem tailSeriesScale_hasReserve (c : ℂ) (x : TailSeries C D i hi) (hx : TailSeriesHasReserve x) :
    TailSeriesHasReserve (x.scale c) := by
  intro a
  classical
  by_cases ha : a ∈ x.support
  · simp only [TailSeries.scale, dite_eq_left ha]
    apply coefTailCast_hasReserve
    apply coefTailMul_hasReserve
    · exact coefTailConst_hasReserve c
    · exact hx a
  · simp only [TailSeries.scale, dite_eq_right ha]
    exact coefTailZero_hasReserve

theorem tailSeriesPosPart_hasReserve (x : TailSeries C D i hi) (hx : TailSeriesHasReserve x) :
    TailSeriesHasReserve x.posPart := by
  intro a
  classical
  by_cases ha : a = 0
  · simp only [TailSeries.posPart, if_pos ha]
    exact coefTailZero_hasReserve
  · simpa only [TailSeries.posPart, if_neg ha] using hx a

theorem tailSeriesEuler_hasReserve (x : TailSeries C D i hi) (hx : TailSeriesHasReserve x) :
    TailSeriesHasReserve x.euler := by
  intro a
  classical
  by_cases ha : a ∈ x.support \ {0}
  · simp only [TailSeries.euler, dite_eq_left ha]
    apply coefTailCast_hasReserve
    apply coefTailMul_hasReserve
    · exact coefTailConst_hasReserve (a : ℂ)
    · exact hx a
  · simp only [TailSeries.euler, dite_eq_right ha]
    exact coefTailZero_hasReserve

theorem tailSeriesLocSum_hasReserve (s : ℕ → TailSeries C D i hi) (δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ n, ∀ a ∈ (s n).support, n * δ ≤ a) (paid : ∀ n, TailSeriesHasReserve (s n)) :
    TailSeriesHasReserve (TailSeries.locSum s δ hδ hs) := by
  intro a
  apply coefTailSum_hasReserve
  intro x hx
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
  exact paid n a

theorem tailSeriesPow_hasReserve (x : TailSeries C D i hi) (hx : TailSeriesHasReserve x)
    (n : ℕ) (control : x.PowerControl n) : TailSeriesHasReserve (x.pow n control) := by
  induction n with
  | zero => exact tailSeriesConstant_hasReserve 1
  | succ n ih =>
    rw [TailSeries.pow_succ]
    exact tailSeriesMul_hasReserve _ x _ (ih _) hx

theorem tailSeriesGeom_hasReserve (x : TailSeries C D i hi) (hx : TailSeriesHasReserve x)
    (positive : x.Positive) (control : ∀ n, x.PowerControl n) :
    TailSeriesHasReserve (x.geom positive control) := by
  dsimp only [TailSeries.geom]
  apply tailSeriesLocSum_hasReserve
  intro n
  exact tailSeriesPow_hasReserve x hx n (control n)

theorem tailSeriesExp_hasReserve (x : TailSeries C D i hi) (hx : TailSeriesHasReserve x)
    (positive : x.Positive) (control : ∀ n, x.PowerControl n) :
    TailSeriesHasReserve (x.exp positive control) := by
  dsimp only [TailSeries.exp]
  apply tailSeriesLocSum_hasReserve
  intro n
  exact tailSeriesScale_hasReserve _ _ (tailSeriesPow_hasReserve x hx n (control n))

#print axioms tailSeriesGeom_hasReserve
#print axioms tailSeriesExp_hasReserve

end Hilbert16.CleanRoom
