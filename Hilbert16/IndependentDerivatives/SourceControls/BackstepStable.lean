import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # Extending the backward interval of a fixed packet formula

Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,95–109,291–313.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} {slot : ComplexDerivativeSlot (n + k)}

/-- The finite formula is unchanged when the family pays for a longer
backward interval. Source: 03-separation.tex:91–112,1380–1392 and
04-calculus.tex:46–77,291–313,356–402. -/
structure BackstepStable (C : PacketCore Tag F n b) {P : PacketRequest m n k b → Prop}
    (output : PacketRequest m n k b → PacketRequest m n k b)
    (prepare : ∀ R, P R → PacketRequest m n k b)
    (domains : ∀ R (h : P R) W, (prepare R h).Refines W →
      ∀ T : PacketTest F n b W, PacketEvaluation C T → Bool → PacketLabel m → Set ℂ)
    (need : PacketRequest m n k b → ℝ → ℝ) : Prop where
  /-- All other controls and finite occurrences stay fixed.
  Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77. -/
  demand : ∀ R (h : P R) c (hc : R.backstep ≤ c) (h' : P (R.withBackstep c hc)),
    prepare (R.withBackstep c hc) h' =
      { prepare R h with backstep := c, backstep_positive := R.backstep_positive.trans_le hc }
  /-- The actual test and determinations stay fixed.
  Source: 04-calculus.tex:95–109,245–268,356–402. -/
  domain : ∀ R (h : P R) c (hc : R.backstep ≤ c) (h' : P (R.withBackstep c hc)) W
    (hw : (prepare R h).Refines W) (hw' : (prepare (R.withBackstep c hc) h').Refines W)
    (T : PacketTest F n b W) (E : PacketEvaluation C T),
    domains (R.withBackstep c hc) h' W hw' T E = domains R h W hw T E
  /-- The side estimate uses the same exponents and growth constants.
  Source: 03-separation.tex:132–147 and 04-calculus.tex:288–313. -/
  side : ∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K,
    need (R.withBackstep c hc) K = need R K
  /-- Whole-room label coverage implies this pointwise consequence. On the
  selected family, the sufficient hypothesis is coverage of the input packet
  at the same point, including its requested background occurrences.
  Source: 03-separation.tex:91–112 and 04-calculus.tex:95–109. -/
  covers : ∀ R (h : P R) W (hw : (prepare R h).Refines W)
    (T : PacketTest F n b W) (E : PacketEvaluation C T) z,
    T.CoverAt E.domain E.backgroundRawDomain z →
      ∀ sign α, T.MainDemandAt (output R) sign α z → z ∈ domains R h W hw T E sign α

/-- Stability for a chosen tail. Source: 04-calculus.tex:46–77,245–313. -/
abbrev TailBackstepStable (T : PacketTailCore C D p π g) : Prop :=
  BackstepStable C (tailRequested p π) T.demand
    (fun R h W hw U E => (T.evaluate R h W hw U E).domain) T.sideNeed

/-- Stability at the designated slot. Source: 04-calculus.tex:46–77,356–402. -/
abbrev SymbolBackstepStable (S : OwningDerivativeSymbol C p slot) : Prop :=
  BackstepStable C (requestedTailRequest p) S.demand
    (fun R h W hw U E => (S.evaluate R h W hw U E).domain) S.sideNeed

/-- Stability of the first band in an expansion.
Source: 04-calculus.tex:46–77,101–109,315–354. -/
abbrev RootBackstepStable {hi : p.val + 1 < m} {BD : BandData C D p hi π g}
    {BA : BandAtlas BD} (R : BandRootEstimates BA) : Prop :=
  BackstepStable C (bandPart p π) R.demand
    (fun L h W hw U E => (R.evaluate L h W hw U E).domain) R.sideNeed

/-- The selected symbol reads the zero-prefix tail's own demand and evaluation.
Source: 04-calculus.tex:95–109,356–402. -/
theorem symbolBackstep_of_tail (T : SymbolTail C D p slot)
    (stable : TailBackstepStable T.toPacketTailCore) : SymbolBackstepStable T.toSymbol where
  demand R h c hc h' := stable.demand R (TailRequest.toPrefix h) c hc (TailRequest.toPrefix h')
  domain R h c hc h' := stable.domain R (TailRequest.toPrefix h) c hc (TailRequest.toPrefix h')
  side := stable.side
  covers R h := stable.covers R (TailRequest.toPrefix h)

/-- A longer interval does not change the finite data used in the growth bound.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,288–313. -/
theorem sameShape_withBackstep (R : PacketRequest m n k b) (c : ℝ) (hc : R.backstep ≤ c) :
    (R.withBackstep c hc).SameGrowthShape R := ⟨rfl, rfl, rfl, rfl⟩

/-- The prepared family pays the extended demand up to its own backstep.
Source: 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,291–313. -/
theorem tail_demand_withBackstep {T : PacketTailCore C D p π g} (stable : TailBackstepStable T)
    {R W : PacketRequest m n k b} (h : PrefixTailRequest p π R)
    (hw : (T.demand R h).Refines W) (hc : R.backstep ≤ W.backstep) :
    (T.demand (R.withBackstep W.backstep hc) h).Refines W := by
  rw [stable.demand R h W.backstep hc h]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_,h12,h13,h14⟩ := hw
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,le_rfl,h12,h13,h14⟩

/-- The two evaluations use the same packet lift at every label.
Source: 04-calculus.tex:95–109,223–241. -/
theorem tail_label_lifts {W S S' : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {U : PacketTest F n b W} {E : PacketEvaluation C U}
    (L : TailEvalOn S V E) (L' : TailEvalOn S' V E) (sign : Bool) (α : PacketLabel m) :
    (L.raw sign α).lift = (L'.raw sign α).lift := by
  rcases α with ⟨j, a⟩
  induction j using Fin.lastCases with
  | last => exact (L.terminal_lift sign a).trans (L'.terminal_lift sign a).symm
  | cast j => exact (L.lift sign j a).trans (L'.lift sign j a).symm

/-- Equal selected domains give equality of every jet on the domain.
Source: 04-calculus.tex:95–109,223–241,356–402. -/
theorem tail_label_jets {W S S' : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {U : PacketTest F n b W} {E : PacketEvaluation C U}
    (L : TailEvalOn S V E) (L' : TailEvalOn S' V E) (hd : L.domain = L'.domain)
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k)))
    (z : ℂ) (hz : z ∈ L.domain sign α) :
    (L.raw sign α).jet word z = (L'.raw sign α).jet word z := by
  have hz' : z ∈ L'.domain sign α := hd ▸ hz
  obtain ⟨W₀, r, _, h₀, hr, hloc⟩ := (L.raw sign α).locally_represented z hz
  exact ((hloc z ⟨h₀, hz⟩).2 word).trans
    (evaluation_jet_at_representative (L'.raw sign α) hz'
      ⟨r, (hloc z ⟨h₀, hz⟩).1, hr.trans (tail_label_lifts L L' sign α)⟩ word).symm

end Hilbert16.IndependentDerivatives
