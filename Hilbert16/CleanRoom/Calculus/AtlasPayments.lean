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
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodePays
import Hilbert16.CleanRoom.Calculus.NodeServed
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.OldDemands
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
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

/-- What the old answer pays for one atlas, from the payments of the packets of all sources and of the zero prefixes of the
backgrounds, each at its own threshold. Source: `03-separation.tex:115–205`; `04-calculus.tex:59–71,95–127,356–402`. -/
theorem exists_atlasPaid (X : SheetService G V mark branch J ρ O A (N + 1)) {t : Finset (OldItem m q)} {d : ℕ} (le : N ≤ d)
    (equations : ∀ r, OldItem.raw (.equation r) 0 ∈ t) (Hs : Source m q → RateThreshold m) (κ K p : Source m q → ℝ)
    (common : ∀ s, CommonFar X.serving.actual (Hs s)) (K0 : ∀ s, 0 ≤ K s) (p0 : ∀ s, 0 < p s)
    (paid : ∀ s, RawsPaid X.serving.actual X.old (packetAtlas symbols A₀ s) (itemLabels symbols A₀ clean t s) d (Hs s) (κ s) (K s) (p s))
    {Hf : RateThreshold m} {M K₀ p₀ : ℝ} (commonF : CommonFar X.serving.actual Hf)
    (flat : ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d Hf M K₀ p₀) (K₀0 : 0 ≤ K₀) (p₀0 : 0 < p₀)
    {next : X.Index → Bool → Fin m → Tag}
    (follows : ∀ a sign (j : Fin m) (h : j.val + 1 < m), next a sign j = X.old a sign ⟨j.val + 1, h⟩) :
    ∃ (H : RateThreshold m) (κ' K' p' : ℝ), (∀ {Q : FreePath F} {x : ℝ}, H.Ready Q x → Hf.Ready Q x ∧ ∀ s, (Hs s).Ready Q x) ∧
      (∀ κb : ℝ, (∀ s, |κ s| ≤ κb) → κ' ≤ Nat.card (Source m q) * κb) ∧ AtlasPaid symbols A₀ clean X t d H κ' K' p' M K₀ p₀ next := by
  obtain ⟨Hs', κ', K', p', commonS, readyS, κ0, bound, K0', p0', sources⟩ := exists_sourcesPaid Hs κ K p common K0 p0 paid
  let H : RateThreshold m := ⟨Hf.comparisons ++ Hs'.comparisons⟩
  have split {Q : FreePath F} {x : ℝ} (h : H.Ready Q x) : Hf.Ready Q x ∧ Hs'.Ready Q x := (RateThreshold.ready_append Hf Hs').mp h
  refine ⟨H, κ', K', p', fun h => ⟨(split h).1, readyS (split h).2⟩, bound, ?_⟩
  exact
  { le := le
    κ0 := κ0
    K0 := K0'
    p0 := p0'
    paid := fun a => (sources a).mono subset_rfl le_rfl (fun i x h => (split h).2) le_rfl K0'.le le_rfl le_rfl
    common := commonF.append commonS
    equations := equations
    flat := fun l => FlatPaid.mono (flat l) le_rfl (fun i x h => (split h).1) le_rfl K₀0 le_rfl le_rfl
    K₀0 := K₀0
    p₀0 := p₀0
    follows := follows }

section Jets

variable {sign : Bool} {j : Fin m}

/-- A node read with some derivatives is read with fewer. -/
theorem NodeReads.mono_jets {g : GraphNode G sign j} {J' : ComplexSpace q ≃L[ℝ] ComplexSpace q} {Y : Finset (Source m q × FlagExponent m)}
    {N₀ N₁ : ℕ} {δ a c₀ K : ℝ} (h : NodeReads symbols A₀ clean g J' Y N₁ δ a c₀ K) (le : N₀ ≤ N₁) :
    NodeReads symbols A₀ clean g J' Y N₀ δ a c₀ K :=
  ⟨h.solves, fun w hw => h.inner w (hw.trans (Nat.add_le_add_right le 1)), fun w hw => h.outer w (hw.trans (Nat.add_le_add_right le 1)),
    fun w hw => h.rate w (hw.trans le), fun x hx at' hν t ht => (h.raws x hx at' hν t ht).mono le le_rfl le_rfl, h.inner_regular,
    h.outer_regular, h.margin⟩

/-- The transitions of a node with some derivatives hold with fewer. -/
theorem NodeTransitions.mono_jets {g : GraphNode G sign j} {Z : Finset (Source m q × FlagExponent m)} {β : ℝ} {N₀ N₁ : ℕ} {K : ℝ}
    (h : NodeTransitions symbols A₀ clean g Z β N₁ K) (le : N₀ ≤ N₁) : NodeTransitions symbols A₀ clean g Z β N₀ K :=
  fun x hx at' hν => by
    obtain ⟨T, between, smooth, bound⟩ := h x hx at' hν
    exact ⟨T, between, smooth, fun w hw => bound w (hw.trans le)⟩

/-- Demands of a node paid with some derivatives are paid with more. -/
theorem NodePaid.mono_jets {J' : ComplexSpace q ≃L[ℝ] ComplexSpace q} {Y : Finset (Source m q × FlagExponent m)}
    {Zs : List (Finset (Source m q × FlagExponent m) × ℝ)} {N₀ N₁ : ℕ}
    {δ a c₀ gain : ℝ} {D : Finset (Demand m n k q)} (h : NodePaid G symbols A₀ clean J' sign j Y Zs N₀ δ a c₀ gain D) (le : N₀ ≤ N₁) :
    NodePaid G symbols A₀ clean J' sign j Y Zs N₁ δ a c₀ gain D := fun K => by
  obtain ⟨far, hfar⟩ := h K
  exact ⟨far, fun g distance reads trans zero => hfar g distance (reads.mono_jets le) (fun z hz => (trans z hz).mono_jets le) (zero.mono_jets le)⟩

end Jets

#print axioms exists_atlasPaid
#print axioms NodePaid.mono_jets

end Hilbert16.CleanRoom.Series
