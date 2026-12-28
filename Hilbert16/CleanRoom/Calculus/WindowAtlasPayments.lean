import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasPayments
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedJoins
import Hilbert16.CleanRoom.Calculus.SourceFinite
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAtlasReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Retest.PrefixSupport
/-! # What the old answer pays for one atlas, from the payments of the packets

The packets of all sources and the zero prefixes of the backgrounds are paid on the served trials, each at its own threshold and
constants. Together they are what the old answer pays for one atlas, at one threshold.
Source: `03-separation.tex:115–205`; `04-calculus.tex:59–71,95–127,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}

/-- The source packets and zero prefixes pay one atlas at the supplied
positive floors. Source: `03-separation.tex:115–205`; `04-calculus.tex:59–71,95–127,356–402`. -/
theorem exists_window_atlasPaid_at_floor (X : WindowSheetService G V mark branch J ρ O A (N + 1))
    {t : Finset (OldItem m q)} {d : ℕ} (le : N ≤ d)
    (equations : ∀ r, OldItem.raw (.equation r) 0 ∈ t) (Hs : Source m q → RateThreshold m) (κ K p : Source m q → ℝ)
    (common : ∀ s, CommonFar X.serving.actual (Hs s)) (K0 : ∀ s, 0 ≤ K s)
    {floor : ℝ} (positive : 0 < floor) (floor_le : ∀ s, floor ≤ p s)
    (paid : ∀ s, RawsPaid X.serving.actual X.old (packetAtlas symbols A₀ s) (itemLabels symbols A₀ clean t s) d (Hs s) (κ s) (K s) (p s))
    {Hf : RateThreshold m} {M K₀ p₀ : ℝ} (commonF : CommonFar X.serving.actual Hf)
    (flat : ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d Hf M K₀ p₀) (K₀0 : 0 ≤ K₀) (p₀0 : 0 < p₀)
    {next : X.Index → Bool → Fin m → Tag}
    (follows : ∀ a sign (j : Fin m) (h : j.val + 1 < m), next a sign j = X.old a sign ⟨j.val + 1, h⟩) :
    ∃ (H : RateThreshold m) (κ' K' : ℝ), (∀ {Q : FreePath F} {x : ℝ}, H.Ready Q x → Hf.Ready Q x ∧ ∀ s, (Hs s).Ready Q x) ∧
      (∀ κb : ℝ, (∀ s, |κ s| ≤ κb) → κ' ≤ Nat.card (Source m q) * κb) ∧
      WindowAtlasPaid symbols A₀ clean X t d H κ' K' floor M K₀ p₀ next := by
  obtain ⟨Hs', κ', K', commonS, readyS, κ0, bound, K0', sources⟩ :=
    exists_sourcesPaid_at_floor Hs κ K p common K0 floor_le paid
  let H : RateThreshold m := ⟨Hf.comparisons ++ Hs'.comparisons⟩
  have split {Q : FreePath F} {x : ℝ} (h : H.Ready Q x) : Hf.Ready Q x ∧ Hs'.Ready Q x := (RateThreshold.ready_append Hf Hs').mp h
  refine ⟨H, κ', K', fun h => ⟨(split h).1, readyS (split h).2⟩, bound, ?_⟩
  exact
  { le := le
    κ0 := κ0
    K0 := K0'
    p0 := positive
    paid := fun a => (sources a).mono subset_rfl le_rfl (fun i x h => (split h).2) le_rfl K0'.le le_rfl le_rfl
    common := commonF.append commonS
    equations := equations
    flat := fun l => FlatPaid.mono (flat l) le_rfl (fun i x h => (split h).1) le_rfl K₀0 le_rfl le_rfl
    K₀0 := K₀0
    p₀0 := p₀0
    follows := follows }

/-- What the old answer pays for one atlas, from the payments of the packets of all sources and of the zero prefixes of the
backgrounds, each at its own threshold. Source: `03-separation.tex:115–205`; `04-calculus.tex:59–71,95–127,356–402`. -/
theorem exists_window_atlasPaid (X : WindowSheetService G V mark branch J ρ O A (N + 1)) {t : Finset (OldItem m q)} {d : ℕ} (le : N ≤ d)
    (equations : ∀ r, OldItem.raw (.equation r) 0 ∈ t) (Hs : Source m q → RateThreshold m) (κ K p : Source m q → ℝ)
    (common : ∀ s, CommonFar X.serving.actual (Hs s)) (K0 : ∀ s, 0 ≤ K s) (p0 : ∀ s, 0 < p s)
    (paid : ∀ s, RawsPaid X.serving.actual X.old (packetAtlas symbols A₀ s) (itemLabels symbols A₀ clean t s) d (Hs s) (κ s) (K s) (p s))
    {Hf : RateThreshold m} {M K₀ p₀ : ℝ} (commonF : CommonFar X.serving.actual Hf)
    (flat : ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d Hf M K₀ p₀) (K₀0 : 0 ≤ K₀) (p₀0 : 0 < p₀)
    {next : X.Index → Bool → Fin m → Tag}
    (follows : ∀ a sign (j : Fin m) (h : j.val + 1 < m), next a sign j = X.old a sign ⟨j.val + 1, h⟩) :
    ∃ (H : RateThreshold m) (κ' K' p' : ℝ), (∀ {Q : FreePath F} {x : ℝ}, H.Ready Q x → Hf.Ready Q x ∧ ∀ s, (Hs s).Ready Q x) ∧
      (∀ κb : ℝ, (∀ s, |κ s| ≤ κb) → κ' ≤ Nat.card (Source m q) * κb) ∧ WindowAtlasPaid symbols A₀ clean X t d H κ' K' p' M K₀ p₀ next := by
  obtain ⟨floor, positive, floor_le⟩ := exists_positive_floor p p0
  obtain ⟨H, κ', K', ready, bound, estimates⟩ := exists_window_atlasPaid_at_floor X le equations Hs κ K p
    common K0 positive floor_le paid commonF flat K₀0 p₀0 follows
  exact ⟨H, κ', K', floor, ready, bound, estimates⟩

#print axioms exists_window_atlasPaid_at_floor
#print axioms exists_window_atlasPaid

end Hilbert16.CleanRoom.Series
