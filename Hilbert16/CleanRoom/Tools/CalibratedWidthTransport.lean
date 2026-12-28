import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.CalibratedChargeTransport
import Hilbert16.CleanRoom.Tools.CalibrationReplayTrace
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetestChargesAtHits
import Hilbert16.CleanRoom.Tools.RetestLiteralFactors
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Width charges at matched calibrated boundaries

The width exponent is read at the corresponding first store of each
calibrated change. Its derivative rows are paid by the principal width
on the same selected flag. Source: `05-elimination.tex:264–281,792–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem drop_flatMap_take {α β : Type} (f : α → List β) (xs : List α) (j : ℕ) :
    (xs.flatMap f).drop ((xs.take j).flatMap f).length = (xs.drop j).flatMap f := by
  have split : xs.flatMap f = (xs.take j).flatMap f ++ (xs.drop j).flatMap f := by
    rw [← List.flatMap_append,List.take_append_drop]
  exact (congrArg (fun l => l.drop ((xs.take j).flatMap f).length) split).trans List.drop_left

private theorem LiftedChange.each_literal_store {m k M K e : ℕ} {cs : List (Change m k)} {ds : List (Change M K)}
    (pairs : List.Forall₂ (LiftedChange source e) cs ds) (g : Fin m ↪o Fin M)
    (literal : List.Forall₂ (fun i j => j.literalExponents M = (i.literalExponents m).map (extendScaleCoefficient g))
      (cs.flatMap Change.instructions) (ds.flatMap Change.instructions))
    {j : ℕ} {c : Change m k} {d : Change M K} (old : cs[j]? = some c) (new : ds[j]? = some d) :
    List.Forall₂ (fun i j => j.literalExponents M = (i.literalExponents m).map (extendScaleCoefficient g))
      c.instructions d.instructions := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp old
  obtain ⟨hr, rfl⟩ := List.getElem?_eq_some_iff.mp new
  let r := ((cs.take j).flatMap Change.instructions).length
  have tail := List.forall₂_drop r literal
  change List.Forall₂ _ ((cs.flatMap Change.instructions).drop ((cs.take j).flatMap Change.instructions).length)
    ((ds.flatMap Change.instructions).drop ((cs.take j).flatMap Change.instructions).length) at tail
  conv at tail => rhs; rw [LiftedChange.prefix_length pairs j]
  rw [drop_flatMap_take,drop_flatMap_take,List.drop_eq_getElem_cons hl,List.drop_eq_getElem_cons hr,
    List.flatMap_cons,List.flatMap_cons] at tail
  have len : (cs[j]'hl).instructions.length = (ds[j]'hr).instructions.length :=
    ((List.forall₂_iff_get.mp pairs).2 j hl hr).1.length_eq
  have head := List.forall₂_take (cs[j]'hl).instructions.length tail
  rw [List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl] at head
  conv at head => rhs; rw [len,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
  exact head

namespace Segment

variable {X Y I K D : Endpoint source}

/-- The selected replay retains the exact principal width of each
thickness step in the original calibrated list. -/
theorem width_charges_of_calibrated_replay (B : Segment X X Y) (C : Segment X I K) (V : Segment X I D)
    (plain : B.Plain) (hB : B.Hits) (hV : V.Hits) (ret : V.retention = C.retention)
    {p : Retention Y K} {skip e : ℕ} (receipt : p.StageReceipts skip)
    (ins : p.sameInsertion C.retention) (first : I.path.length = X.path.length + skip)
    (pairs : List.Forall₂ (LiftedChange source e) B.changes C.changes)
    (allowed : ∀ c ∈ B.changes, c.StructuralOrThickness)
    {t : ℕ → ℕ} (ht : StrictMono t) (clock : ∀ a, V.index a = B.index (t a)) {ρ σ : ℕ → ℝ} (power : ℕ)
    (width : ∀ᶠ a in atTop, 0 ≤ V.hitScale σ a ∧ (V.hitScale σ a)^power ≤ B.hitScale ρ (t a))
    (paid : B.chargesAtHits ρ) :
    ∀ c ∈ C.changes, ∀ γ ∈ Factors.widthCosts I.F c,
      Factors.moderate γ (fun a => I.field.scale (V.atStart (D.anchors.point a))) (V.hitScale σ) := by
  have lit := receipt.literal_pairs B.earlier C.earlier ins
  have lit := List.forall₂_drop X.path.length lit
  rw [← B.expands,List.drop_append_of_le_length (by simp [Endpoint.instructions]),
    List.drop_of_length_le (by simp [Endpoint.instructions]),List.nil_append] at lit
  simp only [Endpoint.instructions,List.length_map,Nat.sub_self,List.drop_zero] at lit
  rw [List.drop_drop,Nat.add_comm skip X.path.length,← first] at lit
  have tail : K.instructions.drop I.path.length = C.changes.flatMap Change.instructions := by
    rw [← C.expands,← show I.instructions.length = I.path.length from List.length_map _,List.drop_left]
  change List.Forall₂ _ _ (K.instructions.drop I.path.length) at lit
  rw [tail] at lit
  intro c mem γ seen
  obtain ⟨j,hj,atj⟩ := List.mem_iff_getElem.mp mem
  have read : C.changes[j]? = some c := (List.getElem?_eq_getElem hj).trans (congrArg some atj)
  have old := pairs.length_eq.symm ▸ hj
  let c₀ := B.changes[j]'old
  have oldAt : B.changes[j]? = some c₀ := List.getElem?_eq_getElem old
  have pair : LiftedChange source e c₀ c := atj ▸ (List.forall₂_iff_get.mp pairs).2 j old hj
  have kind := pair.2.1
  cases c <;> simp only [Factors.widthCosts,List.not_mem_nil] at seen
  all_goals try exact (show False from kind).elim
  case thickness b u f =>
    have oldKind := allowed c₀ (List.getElem_mem old)
    have thick : ¬ c₀.Structural := fun h => pair.2.2.1.mp h
    generalize h : c₀ = oldC at thick oldKind oldAt pair
    cases oldC
    all_goals try exact (thick trivial).elim
    all_goals try exact (show False from oldKind).elim
    case thickness b₀ u₀ f₀ =>
      have exponent := lifted_thickness_exponent C.retention.node
        (LiftedChange.each_literal_store pairs C.retention.node lit oldAt read)
      have oldPaid : f₀.width.exponent ∈ Factors.inventory X.F X.instructions B.changes := by
        apply (Factors.mem_inventory_iff _ _ _).mpr
        refine ⟨j,_,oldAt,?_⟩
        exact List.mem_append_left _ List.mem_cons_self
      have principal := B.moderate_retested_at_hits V plain hB hV ht clock power width (paid _ oldPaid)
      rw [ret,← exponent] at principal
      rcases List.mem_cons.mp seen with rfl | row
      · exact principal
      · obtain ⟨hm, scales⟩ := V.earlier.scale_positions
        exact principal.rows D.anchors.flag hm scales row

#print axioms width_charges_of_calibrated_replay

end Segment
end Hilbert16.CleanRoom
