import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PointReply
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedJoins
import Hilbert16.CleanRoom.Calculus.SourceFinite
import Hilbert16.CleanRoom.Calculus.SourceSteps
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The payments of all sources from the payments of their packets

There are finitely many sources: the scalar, the equations and the owning derivative symbols. When the packet of every source pays
its raw functions at the labels read from some items, each at its own threshold and constants, all sources are paid at one threshold
and one set of constants.
Source: `03-separation.tex:115–205`; `04-calculus.tex:59–71,95–127,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- Finitely many thresholds common far out are all ready beyond one threshold common far out. -/
theorem exists_common_threshold_of_finite (A : ControlledPacketTests F b R ι) {α : Type} [Finite α] (H : α → RateThreshold m)
    (common : ∀ a, CommonFar A (H a)) : ∃ G : RateThreshold m, CommonFar A G ∧
      ∀ {P : FreePath F} {u : ℝ}, G.Ready P u → ∀ a, (H a).Ready P u := by
  classical
  haveI := Fintype.ofFinite α
  refine ⟨⟨(Finset.univ : Finset α).toList.flatMap fun a => (H a).comparisons⟩, fun d hd => ?_, fun ready a d hd => ?_⟩
  · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp hd
    exact common a d h
  · exact ready d (List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), hd⟩)

variable {Tag : Type} {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}
  {O : PacketRequest m (n + q) k (Fin.append b u)}

/-- Combine the packet payments at the specified common source floor.
Source: `03-separation.tex:115–205`; `04-calculus.tex:59–71,95–127,356–402`. -/
theorem exists_sourcesPaid_at_floor {T : ControlledPacketTests F (Fin.append b u) O ι}
    {mark : ι → Bool → Fin m → Tag} {t : Finset (OldItem m q)}
    {d : ℕ} (H : Source m q → RateThreshold m) (κ K p : Source m q → ℝ) (common : ∀ s, CommonFar T (H s)) (K0 : ∀ s, 0 ≤ K s)
    {floor : ℝ} (floor_le : ∀ s, floor ≤ p s)
    (paid : ∀ s, RawsPaid T mark (packetAtlas symbols A₀ s) (itemLabels symbols A₀ clean t s) d (H s) (κ s) (K s) (p s)) :
    ∃ (H' : RateThreshold m) (κ' K' : ℝ), CommonFar T H' ∧ (∀ {P : FreePath F} {x : ℝ}, H'.Ready P x → ∀ s, (H s).Ready P x) ∧
      0 ≤ κ' ∧ (∀ κb : ℝ, (∀ s, |κ s| ≤ κb) → κ' ≤ Nat.card (Source m q) * κb) ∧ 0 < K' ∧
      SourcesPaid symbols A₀ clean T mark t d H' κ' K' floor := by
  classical
  haveI := Fintype.ofFinite (Source m q)
  obtain ⟨H', common', ready⟩ := exists_common_threshold_of_finite T H common
  let κ' : ℝ := ∑ s, |κ s|
  let K' : ℝ := 1 + ∑ s, |K s|
  have hκ (s : Source m q) : κ s ≤ κ' :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun s => |κ s|) (fun s _ => abs_nonneg _) (Finset.mem_univ s))
  have hK (s : Source m q) : K s ≤ K' :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun s => |K s|) (fun s _ => abs_nonneg _) (Finset.mem_univ s)).trans
      (le_add_of_nonneg_left zero_le_one))
  refine ⟨H', κ', K', common', ready, Finset.sum_nonneg fun s _ => abs_nonneg _, fun κb h => ?_,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun s _ => abs_nonneg _), fun s => ?_⟩
  · refine (Finset.sum_le_sum fun s _ => h s).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  exact RawsPaid.source symbols A₀
    ((paid s).mono subset_rfl le_rfl (fun i x h => ready h s) (hκ s) (K0 s) (hK s) (floor_le s))

/-- The payments of the packets of all sources at their own thresholds and constants pay all sources at one threshold and one set of
constants. Source: `03-separation.tex:115–205`; `04-calculus.tex:59–71,95–127,356–402`. -/
theorem exists_sourcesPaid {T : ControlledPacketTests F (Fin.append b u) O ι} {mark : ι → Bool → Fin m → Tag} {t : Finset (OldItem m q)}
    {d : ℕ} (H : Source m q → RateThreshold m) (κ K p : Source m q → ℝ) (common : ∀ s, CommonFar T (H s)) (K0 : ∀ s, 0 ≤ K s)
    (p0 : ∀ s, 0 < p s)
    (paid : ∀ s, RawsPaid T mark (packetAtlas symbols A₀ s) (itemLabels symbols A₀ clean t s) d (H s) (κ s) (K s) (p s)) :
    ∃ (H' : RateThreshold m) (κ' K' p' : ℝ), CommonFar T H' ∧ (∀ {P : FreePath F} {x : ℝ}, H'.Ready P x → ∀ s, (H s).Ready P x) ∧
      0 ≤ κ' ∧ (∀ κb : ℝ, (∀ s, |κ s| ≤ κb) → κ' ≤ Nat.card (Source m q) * κb) ∧ 0 < K' ∧ 0 < p' ∧
      SourcesPaid symbols A₀ clean T mark t d H' κ' K' p' := by
  obtain ⟨floor, positive, floor_le⟩ := exists_positive_floor p p0
  obtain ⟨H', κ', K', common', ready, κ0, bound, K0', estimates⟩ :=
    exists_sourcesPaid_at_floor H κ K p common K0 floor_le paid
  exact ⟨H', κ', K', floor, common', ready, κ0, bound, K0', positive, estimates⟩

#print axioms exists_common_threshold_of_finite
#print axioms exists_sourcesPaid_at_floor
#print axioms exists_sourcesPaid

end Hilbert16.CleanRoom.Series
