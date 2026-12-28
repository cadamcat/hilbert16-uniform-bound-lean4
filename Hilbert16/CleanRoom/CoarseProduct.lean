import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CoarseRegime
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.ReadingProduct
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The real product at an immediate coarse exit

Take a common ordinary radius for the scalar estimate and
the retained readings. On slices that fix the original free
inputs the new restriction still contains a fixed neighborhood
of every sufficiently late reference point.
Source: `04-calculus.tex:223–241,1107–1137`, `05-elimination.tex:636–673,687–705`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X J : Endpoint source}
  {p : Retention X J} {s : ℕ → ℕ} {w : StageWidth J}

theorem Retention.Starts.product_of_regimes (start : p.Starts s)
    (test : Space (J.n + J.k) → Prop)
    (pay : ∀ B : PacketRegimeWitness J.field.core, ∀ᶠ a in atTop, test (B.point a)) :
    ∃ (U : Set (Space J.n)) (W : Set (Space J.k)) (δ : ℝ),
      Inside J.field.core U W ∧
      (∀ x ∈ productSet U W, p.reads x ∧ test x) ∧ 0 < δ ∧
      ∀ᶠ a in atTop, ∀ x ∈ J.field.core.realDomain, dist x (J.anchors.point a) < δ →
        x ∈ frozenSlice p.free J.anchors.point a → x ∈ productSet U W := by
  obtain ⟨r, hr, room⟩ := start.readings
  obtain ⟨u, hu, box⟩ := ordinary_free_box J.anchors test pay 1
  let c := min r u
  have hc : 0 < c := lt_min hr hu
  have near : ∀ᶠ a in atTop, dist (J.field.ordinaryInput (J.anchors.point a)) J.b < c / 2 :=
    J.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hc))
  apply product_reading_room J.anchors p.free (fun x => p.reads x ∧ test x)
  refine ⟨min 1 (c / 2), lt_min one_pos (half_pos hc), ?_⟩
  filter_upwards [room, box, near] with a ha hb hn
  obtain ⟨ε, hε, applyAt⟩ := ha
  refine ⟨ε, hε, ?_⟩
  intro x hx close free
  have d : dist (J.field.ordinaryInput x) (J.field.ordinaryInput (J.anchors.point a)) ≤
      dist x (J.anchors.point a) :=
    (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.castAdd J.k j)
  have short : dist (J.field.ordinaryInput x) J.b < c :=
    (dist_triangle _ _ _).trans_lt ((add_lt_add
      (d.trans_lt (lt_min_iff.mp close).2) hn).trans_eq (add_halves c))
  refine ⟨applyAt x hx (lt_min_iff.mp short).1 free, hb x hx ?_ ?_⟩
  · intro j
    exact (dist_le_pi_dist (J.field.ordinaryInput x) J.b j).trans_lt (lt_min_iff.mp short).2
  · intro j
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ _).trans (lt_min_iff.mp close).1.le

theorem Retention.Starts.coarse_product (calculus : Packages.FormulaPacketClosure source)
    (start : p.Starts s) (i : Fin (X.d + 1)) (reg : w.Regular J)
    (small : ∀ nz : ¬ (J.slots (p.slot i)).core.tree.array.IsZero,
      ∀ N : ℕ, ∀ᶠ a in atTop,
        |J.leadingSize (p.slot i) nz a| ≤ w.current J (J.anchors.point a) ^ N) (M : ℕ) :
    ∃ (U : Set (Space J.n)) (W : Set (Space J.k)) (δ : ℝ),
      Inside J.field.core U W ∧
      (∀ x ∈ productSet U W, p.reads x ∧ 0 < w.current J x ∧
        |(J.slots (p.slot i)).value x| ≤ w.current J x ^ M) ∧ 0 < δ ∧
      ∀ᶠ a in atTop, ∀ x ∈ J.field.core.realDomain, dist x (J.anchors.point a) < δ →
        x ∈ frozenSlice p.free J.anchors.point a → x ∈ productSet U W :=
  start.product_of_regimes _ fun B => Endpoint.coarse_on_regime calculus reg B small M

#print axioms Retention.Starts.product_of_regimes
#print axioms Retention.Starts.coarse_product

end Hilbert16.CleanRoom
