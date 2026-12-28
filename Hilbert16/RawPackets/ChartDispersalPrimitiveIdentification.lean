import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.FlagRealDomainChart
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
/-!
# Primitive identification of chart dispersals

A local identity of the represented primitive jets changes their kernel
identification while retaining the chart atlas and the entire finite plans.
The original construction is fixed before any chart or free room restriction.
Source: 04-calculus.tex:95–122; 10-terminal.tex:1031–1043.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K0 K1 : ScalarKernel a}
    {model0 : PrimitiveCertificate K0} {model1 : PrimitiveCertificate K1}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {A0 : PrimitiveFlagMap model0 D} {word0 : List (Fin a)}
    {array : PairedArray m n b} {E : FlagChartExtension D}

/-- The represented real jets agree on the existing coordinate domain. -/
def PrimitiveJetAgreement (A0 : PrimitiveFlagMap model0 D) (word0 : List (Fin a))
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a)) : Prop :=
  ∀ x ∈ D.domain, independentJet word1 K1.transfer (A1.arguments x) =
    independentJet word0 K0.transfer (A0.arguments x)

/-- Identify the same raw atlas with a second represented primitive jet. -/
def FlagRawJet.reidentifyPrimitive (J : FlagRawJet A0 word0 array E)
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A0 word0 A1 word1) :
    FlagRawJet A1 word1 array E where
  toPacketAtlas := J.toPacketAtlas
  tree_array := J.tree_array
  freeDomain := J.freeDomain
  freeDomain_open := J.freeDomain_open
  freeDomain_inside := J.freeDomain_inside
  reference_free := J.reference_free
  realCentral := J.realCentral
  realRawRoot := J.realRawRoot
  actual_jet := fun x hx => (J.actual_jet x hx).trans
    (congrArg (fun r : ℝ => (r : ℂ))
      (hAgreement x (flagRealDomain_subset E J.freeDomain_inside hx)).symm)
  Cutoff := J.Cutoff
  cutoff := J.cutoff
  cutoff_real := J.cutoff_real

/-- Transport the whole original finite plan on the identified raw jet.
The quantitative plan, truncations and background truncations are literal copies.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–122. -/
def FlagRawJet.reidentifyPrimitivePlan (J : FlagRawJet A0 word0 array E)
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A0 word0 A1 word1) (hm : 0 < m)
    {R : PacketRequest m n k b} (P : PlannedPacketRequest (J.toCore hm) R) :
    PlannedPacketRequest ((J.reidentifyPrimitive A1 word1 hAgreement).toCore hm) R where
  toQuantitativePacketPlan := P.toQuantitativePacketPlan
  buffer_requests := P.buffer_requests
  safe_interval := P.safe_interval
  collar_window := P.collar_window
  truncation := P.truncation
  truncation_terms := P.truncation_terms
  child_use := P.child_use
  backgroundTruncation := P.backgroundTruncation
  backgroundTruncation_terms := P.backgroundTruncation_terms
  background_child_use := P.background_child_use

/-- A dispersal with the specified copied jet, whole plans and numerical data.
The plan equalities compare two plans on the identified jet; the restricted
core equalities are also within that identification, not between the original
and identified total real functions. -/
structure ChartDispersal.PrimitiveIdentificationData
    (X : ChartDispersal A0 word0 array E)
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A0 word0 A1 word1) where
  dispersal : ChartDispersal A1 word1 array E
  jet : dispersal.toFlagRawJet = X.toFlagRawJet.reidentifyPrimitive A1 word1 hAgreement
  plan : ∀ R : PacketRequest m n k b,
    HEq (dispersal.plan R)
      (X.toFlagRawJet.reidentifyPrimitivePlan A1 word1 hAgreement X.nodes_pos (X.plan R))
  working : ∀ R : PacketRequest m n k b,
    (dispersal.plan R).working = (X.plan R).working
  freeDomain : dispersal.freeDomain = X.freeDomain
  coverageBox : dispersal.coverageBox = X.coverageBox
  coherenceOrder : dispersal.coherenceOrder = X.coherenceOrder
  growthBound : dispersal.growthBound = X.growthBound
  growthJetOrder : dispersal.growthJetOrder = X.growthJetOrder
  growthSideWeight : dispersal.growthSideWeight = X.growthSideWeight
  restriction_core : ∀ {E' : FlagChartExtension D}
      (S0 : X.toFlagRawJet.ChartShrink E') (S1 : dispersal.toFlagRawJet.ChartShrink E'),
    S1.free = S0.free →
      S1.jet.toCore dispersal.nodes_pos =
        (S0.jet.reidentifyPrimitive A1 word1 hAgreement).toCore X.nodes_pos
  restriction_plan : ∀ {E' : FlagChartExtension D}
      (S0 : X.toFlagRawJet.ChartShrink E') (S1 : dispersal.toFlagRawJet.ChartShrink E'),
    S1.free = S0.free → ∀ R : PacketRequest m n k b,
      HEq (dispersal.restrictPlan S1 R)
        (S0.jet.reidentifyPrimitivePlan A1 word1 hAgreement X.nodes_pos (X.restrictPlan S0 R))

section PrivateHelpers

variable {A1 : PrimitiveFlagMap model1 D} {word1 : List (Fin a)}

section CoreTransport

variable {J : FlagRawJet A0 word0 array E} {hm : 0 < m}

private def reidEvToNew (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation (J.toCore hm) T) :
    PacketEvaluation ((J.reidentifyPrimitive A1 word1 hAg).toCore hm) T where
  domain := Ev.domain
  domain_open := Ev.domain_open
  raw := Ev.raw
  coverageThreshold := Ev.coverageThreshold
  coverage_ready := Ev.coverage_ready
  requested_band := Ev.requested_band
  lift := Ev.lift
  root_lifts := Ev.root_lifts
  raw_lift := Ev.raw_lift
  background := Ev.background
  logarithm := Ev.logarithm
  background_lift := Ev.background_lift
  logarithm_lift := Ev.logarithm_lift
  background_identity := Ev.background_identity
  logarithm_identity := Ev.logarithm_identity
  backgroundRawDomain := Ev.backgroundRawDomain
  backgroundRawDomain_open := Ev.backgroundRawDomain_open
  backgroundRaw := Ev.backgroundRaw
  backgroundRaw_lift := Ev.backgroundRaw_lift
  terminalLift := Ev.terminalLift
  raw_terminal_lift := Ev.raw_terminal_lift
  backgroundRaw_terminal_lift := Ev.backgroundRaw_terminal_lift
  background_zero_prefix := Ev.background_zero_prefix
  background_zero_value := Ev.background_zero_value
  requested_domains := Ev.requested_domains
  cutoffDomain := Ev.cutoffDomain
  cutoff := Ev.cutoff

private def reidEvToOld (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation ((J.reidentifyPrimitive A1 word1 hAg).toCore hm) T) :
    PacketEvaluation (J.toCore hm) T where
  domain := Ev.domain
  domain_open := Ev.domain_open
  raw := Ev.raw
  coverageThreshold := Ev.coverageThreshold
  coverage_ready := Ev.coverage_ready
  requested_band := Ev.requested_band
  lift := Ev.lift
  root_lifts := Ev.root_lifts
  raw_lift := Ev.raw_lift
  background := Ev.background
  logarithm := Ev.logarithm
  background_lift := Ev.background_lift
  logarithm_lift := Ev.logarithm_lift
  background_identity := Ev.background_identity
  logarithm_identity := Ev.logarithm_identity
  backgroundRawDomain := Ev.backgroundRawDomain
  backgroundRawDomain_open := Ev.backgroundRawDomain_open
  backgroundRaw := Ev.backgroundRaw
  backgroundRaw_lift := Ev.backgroundRaw_lift
  terminalLift := Ev.terminalLift
  raw_terminal_lift := Ev.raw_terminal_lift
  backgroundRaw_terminal_lift := Ev.backgroundRaw_terminal_lift
  background_zero_prefix := Ev.background_zero_prefix
  background_zero_value := Ev.background_zero_value
  requested_domains := Ev.requested_domains
  cutoffDomain := Ev.cutoffDomain
  cutoff := Ev.cutoff

private def reidFlagEvToOld (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketFlagEvaluation ((J.reidentifyPrimitive A1 word1 hAg).toCore hm) T) :
    PacketFlagEvaluation (J.toCore hm) T where
  lift := Ev.lift
  root_lifts := Ev.root_lifts
  background := Ev.background
  logarithm := Ev.logarithm
  background_lift := Ev.background_lift
  logarithm_lift := Ev.logarithm_lift
  background_identity := Ev.background_identity
  logarithm_identity := Ev.logarithm_identity
  cutoffDomain := Ev.cutoffDomain
  cutoff := Ev.cutoff

private def reidFlagAtomEvToOld (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketFlagAtomEvaluation ((J.reidentifyPrimitive A1 word1 hAg).toCore hm) T) :
    PacketFlagAtomEvaluation (J.toCore hm) T where
  lift := Ev.lift
  root_lifts := Ev.root_lifts
  background := Ev.background
  logarithm := Ev.logarithm
  background_lift := Ev.background_lift
  logarithm_lift := Ev.logarithm_lift
  background_identity := Ev.background_identity
  logarithm_identity := Ev.logarithm_identity
  cutoffDomain := Ev.cutoffDomain
  cutoff := Ev.cutoff
  backgroundRawDomain := Ev.backgroundRawDomain
  backgroundRawDomain_open := Ev.backgroundRawDomain_open
  backgroundRaw := Ev.backgroundRaw
  backgroundRaw_lift := Ev.backgroundRaw_lift
  terminalLift := Ev.terminalLift
  backgroundRaw_terminal_lift := Ev.backgroundRaw_terminal_lift
  background_zero_prefix := Ev.background_zero_prefix
  background_zero_value := Ev.background_zero_value

private def reidToAtom (hAg : PrimitiveJetAgreement A0 word0 A1 word1) :
    PacketAtom (J.toCore hm) → PacketAtom ((J.reidentifyPrimitive A1 word1 hAg).toCore hm)
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

private def reidOfAtom (hAg : PrimitiveJetAgreement A0 word0 A1 word1) :
    PacketAtom ((J.reidentifyPrimitive A1 word1 hAg).toCore hm) → PacketAtom (J.toCore hm)
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

private theorem reidOfAtom_toAtom (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    (x : PacketAtom (J.toCore hm)) :
    reidOfAtom (J := J) (hm := hm) hAg (reidToAtom (J := J) (hm := hm) hAg x) = x := by
  cases x <;> rfl

private def reidToFormula (hAg : PrimitiveJetAgreement A0 word0 A1 word1) :
    PacketFormula (J.toCore hm) → PacketFormula ((J.reidentifyPrimitive A1 word1 hAg).toCore hm)
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom x => .atom (reidToAtom hAg x)
  | .add f g => .add (reidToFormula hAg f) (reidToFormula hAg g)
  | .mul f g => .mul (reidToFormula hAg f) (reidToFormula hAg g)
  | .inv f => .inv (reidToFormula hAg f)
  | .exp f => .exp (reidToFormula hAg f)
  | .differentiate slot f => .differentiate slot (reidToFormula hAg f)

private theorem reidToFormula_atoms (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    (f : PacketFormula (J.toCore hm)) :
    (reidToFormula (J := J) (hm := hm) hAg f).atoms =
      f.atoms.map (reidToAtom (J := J) (hm := hm) hAg) := by
  induction f with
  | constant => rfl
  | coordinate => rfl
  | atom _ => rfl
  | add _ _ hf hg => simp [reidToFormula, PacketFormula.atoms, hf, hg]
  | mul _ _ hf hg => simp [reidToFormula, PacketFormula.atoms, hf, hg]
  | inv _ hf => simpa [reidToFormula, PacketFormula.atoms] using hf
  | exp _ hf => simpa [reidToFormula, PacketFormula.atoms] using hf
  | differentiate _ _ hf => simpa [reidToFormula, PacketFormula.atoms] using hf

private theorem reidToFormula_eval (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    (v : PacketAtom ((J.reidentifyPrimitive A1 word1 hAg).toCore hm) → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula (J.toCore hm)) :
    (reidToFormula (J := J) (hm := hm) hAg f).eval v =
      f.eval (fun x => v (reidToAtom (J := J) (hm := hm) hAg x)) := by
  induction f with
  | constant => rfl
  | coordinate => rfl
  | atom _ => rfl
  | add _ _ hf hg => simp only [reidToFormula, PacketFormula.eval, hf, hg]
  | mul _ _ hf hg => simp only [reidToFormula, PacketFormula.eval, hf, hg]
  | inv _ hf => simp only [reidToFormula, PacketFormula.eval, hf]
  | exp _ hf => simp only [reidToFormula, PacketFormula.eval, hf]
  | differentiate _ _ hf => simp only [reidToFormula, PacketFormula.eval, hf]

private theorem reidToFormula_regular (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    (v : PacketAtom ((J.reidentifyPrimitive A1 word1 hAg).toCore hm) → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula (J.toCore hm)) (x : ComplexSpace (n + k)) :
    (reidToFormula (J := J) (hm := hm) hAg f).RegularAt v x ↔
      f.RegularAt (fun y => v (reidToAtom (J := J) (hm := hm) hAg y)) x := by
  induction f generalizing x with
  | constant => rfl
  | coordinate => rfl
  | atom _ => rfl
  | add _ _ hf hg => simp only [reidToFormula, PacketFormula.RegularAt, hf, hg]
  | mul _ _ hf hg => simp only [reidToFormula, PacketFormula.RegularAt, hf, hg]
  | inv _ hf => simp only [reidToFormula, PacketFormula.RegularAt, hf, reidToFormula_eval]
  | exp _ hf => simp only [reidToFormula, PacketFormula.RegularAt, hf]
  | differentiate _ _ hf => simp only [reidToFormula, PacketFormula.RegularAt, hf]

private theorem reidToFormula_sum (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    (fs : List (PacketFormula (J.toCore hm))) :
    reidToFormula (J := J) (hm := hm) hAg (PacketFormula.sum fs) =
      PacketFormula.sum (fs.map (reidToFormula (J := J) (hm := hm) hAg)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change PacketFormula.add (reidToFormula hAg f) (reidToFormula hAg (PacketFormula.sum fs)) = _
    rw [ih]
    rfl

private theorem reidToFormula_transition (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    reidToFormula (J := J) (hm := hm) hAg (PacketFormula.transition sign j α terms) =
      PacketFormula.transition sign j α terms := by
  change PacketFormula.add _ (PacketFormula.mul _ (reidToFormula hAg (PacketFormula.sum _))) = _
  rw [reidToFormula_sum, List.map_map]
  rfl

private theorem reidToFormula_backgroundTransition (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    reidToFormula (J := J) (hm := hm) hAg (PacketFormula.backgroundTransition l sign j terms) =
      PacketFormula.backgroundTransition l sign j terms := by
  change PacketFormula.add _ (PacketFormula.mul _ (reidToFormula hAg (PacketFormula.sum _))) = _
  rw [reidToFormula_sum, List.map_map]
  rfl

private theorem reidToFormula_backgroundLabelTransition
    (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    reidToFormula (J := J) (hm := hm) hAg
        (PacketFormula.backgroundLabelTransition l sign j α terms) =
      PacketFormula.backgroundLabelTransition l sign j α terms := by
  change PacketFormula.add _ (PacketFormula.mul _ (reidToFormula hAg (PacketFormula.sum _))) = _
  rw [reidToFormula_sum, List.map_map]
  rfl

private theorem reidToFormula_normalization (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    (sign : Bool) (j : Fin m) (ν : Space m) :
    reidToFormula (J := J) (hm := hm) hAg (PacketFormula.normalization sign j ν) =
      PacketFormula.normalization sign j ν := by
  change PacketFormula.exp (reidToFormula hAg (PacketFormula.sum _)) = _
  rw [reidToFormula_sum, List.map_ofFn]
  rfl

private def reidWithFormula {Tag : Type} {Q : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {Ev : PacketEvaluation Q T} {f g : PacketFormula Q} {U : Set ℂ}
    (h : f = g) (V : FormulaEvaluation Ev f U) : FormulaEvaluation Ev g U where
  atom_domains := h ▸ V.atom_domains
  jet := V.jet
  local_formula := h ▸ V.local_formula

private def reidToFormulaEvaluation (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {Ev : PacketEvaluation (J.toCore hm) T} {f : PacketFormula (J.toCore hm)} {U : Set ℂ}
    (V : FormulaEvaluation Ev f U) :
    FormulaEvaluation (reidEvToNew hAg Ev) (reidToFormula hAg f) U where
  atom_domains := by
    intro x hx
    rw [reidToFormula_atoms] at hx
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    cases x' <;> exact V.atom_domains _ hx'
  jet := V.jet
  local_formula := by
    intro z hz
    obtain ⟨W, v, hW, hzW, hatoms, hreg, hjet⟩ := V.local_formula z hz
    refine ⟨W, fun x => v (reidOfAtom hAg x), hW, hzW, ?_, ?_, ?_⟩
    · intro x hx
      rw [reidToFormula_atoms] at hx
      obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
      cases x' <;> exact hatoms _ hx'
    · intro x hx
      rw [reidToFormula_regular]
      simpa only [reidOfAtom_toAtom] using hreg x hx
    · intro w
      rw [reidToFormula_eval]
      simpa only [reidOfAtom_toAtom] using hjet w

private def reidToMechanism (hAg : PrimitiveJetAgreement A0 word0 A1 word1) {j : Fin m} :
    SourceMechanism (J.toCore hm) j →
      SourceMechanism ((J.reidentifyPrimitive A1 word1 hAg).toCore hm) j
  | .cutoff c r hr hd hl cos hc => .cutoff c r hr hd hl cos hc
  | .join i hi => .join i hi

private theorem reidToMechanism_joinIndex (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {j : Fin m} (μ : SourceMechanism (J.toCore hm) j) :
    (reidToMechanism (J := J) (hm := hm) hAg μ).joinIndex = μ.joinIndex := by
  cases μ <;> rfl

private theorem reidToMechanism_baseline (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    {j : Fin m} (μ : SourceMechanism (J.toCore hm) j) (sign : Bool) :
    (reidToMechanism (J := J) (hm := hm) hAg μ).baseline sign T = μ.baseline sign T := by
  cases μ with
  | cutoff _ _ _ _ _ cos _ => cases cos <;> rfl
  | join _ _ => rfl

private theorem reidToMechanism_region (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {j : Fin m} (μ : SourceMechanism (J.toCore hm) j)
    (Ev : PacketEvaluation (J.toCore hm) T) (sign : Bool) :
    (reidToMechanism hAg μ).region (reidEvToNew hAg Ev) sign = μ.region Ev sign := by
  cases μ <;> rfl

private theorem reidToMechanism_eq_cutoff (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {j : Fin m} {μ : SourceMechanism (J.toCore hm) j}
    {c : (J.toCore hm).Cutoff} {r : Fin m}
    {hr : r < j} {hd : r ∉ Set.range F.freeNode} {hl : ∀ l, l < j → F.coefficient r l = 0}
    {cos : Option (Fin m)} {hc : ∀ l, cos = some l → j ≤ l}
    (h : reidToMechanism (J := J) (hm := hm) hAg μ =
      SourceMechanism.cutoff (C := (J.reidentifyPrimitive A1 word1 hAg).toCore hm)
        c r hr hd hl cos hc) :
    μ = SourceMechanism.cutoff c r hr hd hl cos hc := by
  cases μ with
  | cutoff _ _ _ _ _ _ _ =>
    simp only [reidToMechanism] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | join _ _ => simp [reidToMechanism] at h

private def reidToSource (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {Ev : PacketEvaluation (J.toCore hm) T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (P : PacketSource Ev sign j H) : PacketSource (reidEvToNew hAg Ev) sign j H where
  mechanism := reidToMechanism hAg P.mechanism
  value := P.value
  support := by rw [reidToMechanism_region]; exact P.support
  cost := P.cost
  costLower := P.costLower
  costLower_positive := P.costLower_positive
  cost_comparison := by
    intro z hz hready hv
    rw [reidToMechanism_baseline]
    exact P.cost_comparison z hz hready hv
  cost_positive := P.cost_positive
  prefactor := P.prefactor
  prefactor_positive := P.prefactor_positive
  precision := P.precision
  precision_positive := P.precision_positive
  estimate := P.estimate

private theorem reidOfRequested (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {sign : Bool} {j : Fin m}
    {x : PacketAtom ((J.reidentifyPrimitive A1 word1 hAg).toCore hm)}
    (h : RequestedSourceObject R sign j x) :
    RequestedSourceObject R sign j (reidOfAtom hAg x) := by
  rcases h with ⟨α, rfl, hα⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hα⟩
  · exact Or.inl ⟨α, rfl, hα⟩
  · exact Or.inr (Or.inl ⟨l, rfl⟩)
  · exact Or.inr (Or.inr ⟨l, α, rfl, hα⟩)

private theorem reidLiftedDefect_ofAtom (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation (J.toCore hm) T)
    (x : PacketAtom ((J.reidentifyPrimitive A1 word1 hAg).toCore hm))
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) :
    liftedDefect (x.evaluation (reidEvToNew hAg Ev)) w dir =
      liftedDefect ((reidOfAtom hAg x).evaluation Ev) w dir := by
  cases x <;> rfl

private def reidToDecomposition (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {Ev : PacketEvaluation (J.toCore hm) T} {sign : Bool} {j : Fin m}
    {x : PacketAtom ((J.reidentifyPrimitive A1 word1 hAg).toCore hm)}
    {w : List (ComplexDerivativeSlot (n + k))} {dir : DefectDirection (n + k)}
    {H : RateThreshold m} (P : SourceDecomposition Ev sign j (reidOfAtom hAg x) w dir H) :
    SourceDecomposition (reidEvToNew hAg Ev) sign j x w dir H where
  count := P.count
  source q := reidToSource hAg (P.source q)
  atom_domain := by cases x <;> exact P.atom_domain
  exact_sum := by
    intro z hz
    rw [reidLiftedDefect_ofAtom]
    exact P.exact_sum z (by cases x <;> exact hz)
  root_count := P.root_count

private def reidToUniformTransition (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)}
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition Tf Ev t H K) :
    UniformTransition Tf (fun i => reidEvToNew hAg (Ev i)) t H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation i := reidWithFormula (reidToFormula_transition hAg _ _ _ _)
    (reidToFormulaEvaluation hAg (U.evaluation i))
  estimate := U.estimate

private theorem reidSafeColumn (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {Ev : PacketEvaluation (J.toCore hm) T} {H : RateThreshold m} {K u : ℝ}
    (h : SafeColumn Ev H K u) : SafeColumn (reidEvToNew hAg Ev) H K u :=
  ⟨h.growth, h.entering, h.background_growth, h.background_entering⟩

private def reidToUniformBounds (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)}
    (B : UniformPacketBounds Tf Ev) :
    UniformPacketBounds Tf (fun i => reidEvToNew hAg (Ev i)) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  comparisons_diverge := B.comparisons_diverge
  coverage := B.coverage
  raw_growth := B.raw_growth
  side_growth := B.side_growth
  background_raw_growth := B.background_raw_growth
  background_raw_side := B.background_raw_side
  background_jets := B.background_jets
  safe_columns i a h1 h2 :=
    (B.safe_columns i a h1 h2).imp fun _ hu => ⟨hu.1, reidSafeColumn hAg hu.2⟩
  transition t ht := reidToUniformTransition hAg (B.transition t ht)
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := B.background_join
  background_fringe := B.background_fringe
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources i sign j x hx w hw dir :=
    reidToDecomposition hAg (B.sources i sign j (reidOfAtom hAg x) (reidOfRequested hAg hx) w hw dir)
  source_count i sign j x hx w hw dir :=
    B.source_count i sign j (reidOfAtom hAg x) (reidOfRequested hAg hx) w hw dir
  source_precision i sign j x hx w hw dir q :=
    B.source_precision i sign j (reidOfAtom hAg x) (reidOfRequested hAg hx) w hw dir q
  source_prefactor i sign j x hx w hw dir q :=
    B.source_prefactor i sign j (reidOfAtom hAg x) (reidOfRequested hAg hx) w hw dir q
  source_cost_lower i sign j x hx w hw dir q :=
    B.source_cost_lower i sign j (reidOfAtom hAg x) (reidOfRequested hAg hx) w hw dir q

private def reidOfIndex (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)} {B : UniformPacketBounds Tf Ev}
    (s : PacketSourceIndex (reidToUniformBounds hAg B)) : PacketSourceIndex B where
  member := s.member
  sign := s.sign
  band := s.band
  atom := reidOfAtom hAg s.atom
  requested := reidOfRequested hAg s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

/-- The selected source point and value are unchanged by reidentification.
Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:101–127,407–429. -/
private theorem reidOfIndex_active (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)} {B : UniformPacketBounds Tf Ev}
    (s : PacketSourceIndex (reidToUniformBounds hAg B)) :
    (reidOfIndex hAg s).active = s.active := by
  have eq : (Tf.test s.member).sourceRegion B.threshold s.sign s.band (reidOfAtom hAg s.atom) =
      (Tf.test s.member).sourceRegion B.threshold s.sign s.band s.atom := by
    cases s.atom <;> rfl
  change {z ∈ (Tf.test s.member).sourceRegion B.threshold s.sign s.band (reidOfAtom hAg s.atom) |
    s.term.value z ≠ 0} = _
  rw [eq]
  rfl

private theorem reidOfIndex_joinIndex (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)} {B : UniformPacketBounds Tf Ev}
    (s : PacketSourceIndex (reidToUniformBounds hAg B)) :
    s.term.mechanism.joinIndex = (reidOfIndex hAg s).term.mechanism.joinIndex :=
  reidToMechanism_joinIndex hAg _

private def reidToBackgroundTransition (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundTransition Tf Ev l sign j M H K) :
    UniformBackgroundTransition Tf (fun i => reidEvToNew hAg (Ev i)) l sign j M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  cutoff_positive := U.cutoff_positive
  evaluation i := reidWithFormula (reidToFormula_backgroundTransition hAg _ _ _ _)
    (reidToFormulaEvaluation hAg (U.evaluation i))
  estimate := U.estimate
  zero_child := U.zero_child

private def reidToBackgroundLabelTransition (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val}
    {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundLabelTransition Tf Ev l sign j α M H K) :
    UniformBackgroundLabelTransition Tf (fun i => reidEvToNew hAg (Ev i)) l sign j α M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation i := reidWithFormula (reidToFormula_backgroundLabelTransition hAg _ _ _ _ _)
    (reidToFormulaEvaluation hAg (U.evaluation i))
  estimate := U.estimate

private def reidToFixedSourceLossData (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)}
    (B : UniformPacketBounds Tf Ev) (Fd : FixedSourceLossData Tf Ev B) :
    FixedSourceLossData Tf (fun i => reidEvToNew hAg (Ev i)) (reidToUniformBounds hAg B) where
  normalization i sign r hr := reidWithFormula (reidToFormula_normalization hAg _ _ _)
    (reidToFormulaEvaluation hAg (Fd.normalization i sign r hr))
  joinWeight := Fd.joinWeight
  joinWeight_nonnegative := Fd.joinWeight_nonnegative
  joinReserve := Fd.joinReserve
  joinReserve_positive := Fd.joinReserve_positive
  joinReserve_lt_one := Fd.joinReserve_lt_one
  join_precision_room s j hj :=
    Fd.join_precision_room (reidOfIndex hAg s) j ((reidOfIndex_joinIndex hAg s).symm.trans hj)

private theorem reidToNumericalSourceLossBounds (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)}
    {B : UniformPacketBounds Tf Ev} {Fd : FixedSourceLossData Tf Ev B}
    {epsilon K : ℝ} {H : RateThreshold m}
    (Q : NumericalSourceLossBounds Tf Ev B Fd epsilon K H) :
    NumericalSourceLossBounds Tf (fun i => reidEvToNew hAg (Ev i))
      (reidToUniformBounds hAg B) (reidToFixedSourceLossData hAg B Fd) epsilon K H where
  cost_large s z hz hready :=
    Q.cost_large (reidOfIndex hAg s) z ((reidOfIndex_active hAg s).symm.subset hz) hready
  cutoff_raw_loss s hjoin := by
    have old := Q.cutoff_raw_loss (reidOfIndex hAg s) ((reidOfIndex_joinIndex hAg s).symm.trans hjoin)
    rw [reidOfIndex_active] at old
    exact old
  cutoff_background_raw_loss s hjoin := by
    have old := Q.cutoff_background_raw_loss (reidOfIndex hAg s)
      ((reidOfIndex_joinIndex hAg s).symm.trans hjoin)
    rw [reidOfIndex_active] at old
    exact old
  cutoff_background_loss s hjoin := by
    have old := Q.cutoff_background_loss (reidOfIndex hAg s) ((reidOfIndex_joinIndex hAg s).symm.trans hjoin)
    rw [reidOfIndex_active] at old
    exact old
  cutoff_rule_loss s c r hr hd hl cos hc hrule := by
    have old := Q.cutoff_rule_loss (reidOfIndex hAg s) c r hr hd hl cos hc (reidToMechanism_eq_cutoff hAg hrule)
    rw [reidOfIndex_active] at old
    exact old
  cutoff_normalization_loss s hjoin := by
    have old := Q.cutoff_normalization_loss (reidOfIndex hAg s)
      ((reidOfIndex_joinIndex hAg s).symm.trans hjoin)
    rw [reidOfIndex_active] at old
    exact old
  cutoff_scale_loss s hjoin := by
    have old := Q.cutoff_scale_loss (reidOfIndex hAg s) ((reidOfIndex_joinIndex hAg s).symm.trans hjoin)
    rw [reidOfIndex_active] at old
    exact old
  join_normalization_loss s j hj := by
    have old := Q.join_normalization_loss (reidOfIndex hAg s) j ((reidOfIndex_joinIndex hAg s).symm.trans hj)
    rw [reidOfIndex_active] at old
    exact old
  later_join_normalization_loss s j hj := by
    have old := Q.later_join_normalization_loss (reidOfIndex hAg s) j
      ((reidOfIndex_joinIndex hAg s).symm.trans hj)
    rw [reidOfIndex_active] at old
    exact old
  join_factor_loss s j hj := by
    have old := Q.join_factor_loss (reidOfIndex hAg s) j ((reidOfIndex_joinIndex hAg s).symm.trans hj)
    rw [reidOfIndex_active] at old
    exact old

private theorem reidToSourceLossEvent (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)}
    {B : UniformPacketBounds Tf Ev} {Fd : FixedSourceLossData Tf Ev B}
    (h : FixedSourceLossEvent Tf Ev B Fd) :
    FixedSourceLossEvent Tf (fun i => reidEvToNew hAg (Ev i))
      (reidToUniformBounds hAg B) (reidToFixedSourceLossData hAg B Fd) := by
  intro epsilon hepsilon
  obtain ⟨K₀, H₀, hallowed, hlater⟩ := h epsilon hepsilon
  refine ⟨K₀, H₀, hallowed, fun K H hK hH => ?_⟩
  obtain ⟨hK0, hbounds⟩ := hlater K H hK hH
  exact ⟨hK0, fun hbase => reidToNumericalSourceLossBounds hAg (hbounds hbase)⟩

private def reidToDifferentiatedBounds (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)}
    (B : DifferentiatedPacketBounds Tf Ev) :
    DifferentiatedPacketBounds Tf (fun i => reidEvToNew hAg (Ev i)) where
  toUniformPacketBounds := reidToUniformBounds hAg B.toUniformPacketBounds
  fixedSourceLossData := reidToFixedSourceLossData hAg B.toUniformPacketBounds B.fixedSourceLossData
  sourceLossEvent := reidToSourceLossEvent hAg B.sourceLossEvent
  background_transition l sign j t ht hmt :=
    reidToBackgroundTransition hAg (B.background_transition l sign j t ht hmt)
  background_label_transition l sign j α t ht hα hreq :=
    reidToBackgroundLabelTransition hAg (B.background_label_transition l sign j α t ht hα hreq)
  differentiated_background_join := B.differentiated_background_join

private theorem reidNumericalCrossControl (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)}
    {B : DifferentiatedPacketBounds Tf Ev}
    (h : NumericalChartFrameCrossControl Tf B) :
    NumericalChartFrameCrossControl Tf (reidToDifferentiatedBounds hAg B) := by
  obtain ⟨henter, hscale⟩ := h
  refine ⟨?_, hscale⟩
  intro epsilon hepsilon
  obtain ⟨K₀, H₀, hallowed, hlater⟩ := henter epsilon hepsilon
  refine ⟨K₀, H₀, hallowed, fun K H hK hH => ?_⟩
  obtain ⟨hK0, hbounds⟩ := hlater K H hK hH
  refine ⟨hK0, fun hbase => ?_⟩
  obtain ⟨hcut, hjoin⟩ := hbounds hbase
  exact ⟨fun s hs z hz hready sign j hbelow hfringe =>
      hcut (reidOfIndex hAg s) ((reidOfIndex_joinIndex hAg s).symm.trans hs)
        z ((reidOfIndex_active hAg (B := B.toUniformPacketBounds) s).symm.subset hz) hready sign j hbelow hfringe,
    fun s j₀ hs z hz hready sign j hlt hbelow hfringe =>
      hjoin (reidOfIndex hAg s) j₀ ((reidOfIndex_joinIndex hAg s).symm.trans hs)
        z ((reidOfIndex_active hAg (B := B.toUniformPacketBounds) s).symm.subset hz) hready sign j hlt hbelow hfringe⟩

private theorem reidLabelGrowth (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R L : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)} {K : ℝ}
    (h : PacketLabelGrowth Tf Ev L K) :
    PacketLabelGrowth Tf (fun i => reidEvToNew hAg (Ev i)) L K := by
  obtain ⟨H, hH, hg⟩ := h
  exact ⟨H, hH, ⟨hg.raw_growth, hg.side_growth, hg.background_raw_growth, hg.background_raw_side⟩⟩

private def reidFlagResponse (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketFlagEvaluation ((J.reidentifyPrimitive A1 word1 hAg).toCore hm) (Tf.test i)}
    (P : FlagPacketResponse Tf (fun i => reidFlagEvToOld hAg (Ev i))) :
    FlagPacketResponse Tf Ev where
  family := P.family
  evaluation := fun i => reidEvToNew hAg (P.evaluation i)
  bounds := reidToDifferentiatedBounds hAg P.bounds
  same_inputs := P.same_inputs
  domain_subset := P.domain_subset
  side_weight := P.side_weight
  side_power := P.side_power
  epsilon := P.epsilon
  contours := P.contours
  side_defining := P.side_defining
  cutoff_overlap := P.cutoff_overlap
  seed_coverage := P.seed_coverage
  threshold := P.threshold
  threshold_expressions := P.threshold_expressions
  retained_threshold_expressions := P.retained_threshold_expressions
  family_threshold_expressions := P.family_threshold_expressions
  family_ready := P.family_ready
  family_logarithm := P.family_logarithm
  full_forward_ray := P.full_forward_ray
  lifts := P.lifts

private theorem reidCoherence (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {order : ℕ} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R}
    (K : PacketCoherence (J.toCore hm) order plan) :
    PacketCoherence ((J.reidentifyPrimitive A1 word1 hAg).toCore hm) order
      (fun R => J.reidentifyPrimitivePlan A1 word1 hAg hm (plan R)) where
  identifies := by
    intro R R' ι ι' Tf Tf' Ev Ev' hcov hcov'
    obtain ⟨H, H', hH, hH', hid⟩ := K.identifies R R' ι ι' Tf Tf'
      (fun i => reidEvToOld hAg (Ev i)) (fun i => reidEvToOld hAg (Ev' i)) hcov hcov'
    refine ⟨H, H', hH, hH', ?_⟩
    intro i i' z x ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    cases x with
    | raw s α => exact hid i i' z (.raw s α) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    | backgroundRaw l s α =>
      exact hid i i' z (.backgroundRaw l s α) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    | background s j l =>
      exact hid i i' z (.background s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    | logarithm s j l =>
      exact hid i i' z (.logarithm s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    | cutoff c => exact hid i i' z (.cutoff c) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  identifies_flag := by
    intro R R' ι ι' Tf Tf' Ev Ev' hcov hcov'
    obtain ⟨H, H', hH, hH', hid⟩ := K.identifies_flag R R' ι ι' Tf Tf'
      (fun i => reidFlagAtomEvToOld hAg (Ev i))
      (fun i => reidFlagAtomEvToOld hAg (Ev' i)) hcov hcov'
    refine ⟨H, H', hH, hH', ?_⟩
    intro i i' z x ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    cases x with
    | backgroundRaw l s α =>
      exact hid i i' z (.backgroundRaw l s α) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    | background s j l =>
      exact hid i i' z (.background s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    | logarithm s j l =>
      exact hid i i' z (.logarithm s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
    | cutoff c => exact hid i i' z (.cutoff c) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'

private theorem reidColumnCertificate (hAg : PrimitiveJetAgreement A0 word0 A1 word1)
    {R : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation ((J.reidentifyPrimitive A1 word1 hAg).toCore hm) (Tf.test i)}
    (h : NumericalChartFrameColumnCertificate Tf (fun i => reidEvToOld hAg (Ev i))
      (fun _ Ev' => ChartBackgroundEvaluation J hm Ev')) :
    NumericalChartFrameColumnCertificate Tf Ev
      (fun _ Ev' => ChartBackgroundEvaluation (J.reidentifyPrimitive A1 word1 hAg) hm Ev') := by
  rcases h with ⟨Ev', hlift, hgood, B, hcross, hjoin, hsafe⟩ | ⟨σ, hfin, S, hδ⟩
  · exact Or.inl ⟨fun i => reidEvToNew hAg (Ev' i), hlift, hgood,
      reidToDifferentiatedBounds hAg B, reidNumericalCrossControl hAg hcross,
      fun src => (reidOfIndex_joinIndex hAg src).trans (hjoin (reidOfIndex hAg src)),
      fun i u hu hready => reidSafeColumn hAg (hsafe i u hu hready)⟩
  · refine Or.inr ⟨σ, hfin, S, fun δ hδ0 hδ1 => ?_⟩
    obtain ⟨Ev', hlift, hgood, B, hcross, hjoin, hsafe⟩ := hδ δ hδ0 hδ1
    exact ⟨fun i => reidEvToNew hAg (Ev' i), hlift, hgood,
      reidToDifferentiatedBounds hAg B, reidNumericalCrossControl hAg hcross,
      fun src => (reidOfIndex_joinIndex hAg src).trans (hjoin (reidOfIndex hAg src)),
      fun i u hu hready hSw => reidSafeColumn hAg (hsafe i u hu hready hSw)⟩

end CoreTransport

private def reidDispersal (X : ChartDispersal A0 word0 array E)
    (hAg : PrimitiveJetAgreement A0 word0 A1 word1) :
    ChartDispersal A1 word1 array E where
  toFlagRawJet := X.toFlagRawJet.reidentifyPrimitive A1 word1 hAg
  nodes_pos := X.nodes_pos
  cutoff_values := X.cutoff_values
  cutoff_tags := X.cutoff_tags
  coverageBox := X.coverageBox
  coverageBox_open := X.coverageBox_open
  coverageBox_germ := X.coverageBox_germ
  plan := fun R => X.toFlagRawJet.reidentifyPrimitivePlan A1 word1 hAg X.nodes_pos (X.plan R)
  plan_joins := X.plan_joins
  ordinary_room := X.ordinary_room
  ordinary_chart := X.ordinary_chart
  ordinary_chart_closure := X.ordinary_chart_closure
  plan_coverageBox := X.plan_coverageBox
  coherenceOrder := X.coherenceOrder
  coherence := reidCoherence hAg X.coherence
  plan_comparisons := X.plan_comparisons
  plan_later := X.plan_later
  plan_keeps := X.plan_keeps
  plan_fits := X.plan_fits
  plan_items := X.plan_items
  plan_held := X.plan_held
  growthBound := X.growthBound
  growthBound_sameShape := X.growthBound_sameShape
  planned := by
    intro R ι Tf hcov hrooms Ev
    obtain ⟨resp, htr, hbtr, hgr, hkeep⟩ :=
      X.planned R ι Tf hcov hrooms (fun i => reidFlagEvToOld hAg (Ev i))
    exact ⟨reidFlagResponse hAg resp, htr, hbtr, fun L hL => reidLabelGrowth hAg (hgr L hL), hkeep⟩
  chart_bounds := by
    intro R ι Tf hcov hrooms Ev hEv
    obtain ⟨Ev', ⟨B⟩, hlift, hbg⟩ :=
      X.chart_bounds R ι Tf hcov hrooms (fun i => reidEvToOld hAg (Ev i)) hEv
    exact ⟨fun i => reidEvToNew hAg (Ev' i), ⟨reidToDifferentiatedBounds hAg B⟩, hlift, hbg⟩
  columnStructure := fun R O hO ι Tf hcov hrooms Ev hEv =>
    reidColumnCertificate hAg
      (X.columnStructure R O hO ι Tf hcov hrooms (fun i => reidEvToOld hAg (Ev i)) hEv)
  growthJetOrder := X.growthJetOrder
  plan_growthJetOrder := X.plan_growthJetOrder
  growthSideWeight := X.growthSideWeight
  plan_growthSideWeight := X.plan_growthSideWeight
  growth := fun R ι Tf Ev L hq hw hrooms hEv hL covered =>
    reidLabelGrowth hAg (X.growth R ι Tf (fun i => reidEvToOld hAg (Ev i)) L hq hw hrooms hEv hL covered)
  family_coverage := X.family_coverage
  coverage := X.coverage
  coverage_chart := X.coverage_chart

private def mkPrimitiveIdentificationData (X : ChartDispersal A0 word0 array E)
    (hAg : PrimitiveJetAgreement A0 word0 A1 word1) :
    X.PrimitiveIdentificationData A1 word1 hAg where
  dispersal := reidDispersal X hAg
  jet := rfl
  plan := fun _ => HEq.rfl
  working := fun _ => rfl
  freeDomain := rfl
  coverageBox := rfl
  coherenceOrder := rfl
  growthBound := rfl
  growthJetOrder := rfl
  growthSideWeight := rfl
  restriction_core := by
    intro E' S0 S1 hfree
    rcases S0 with ⟨_, _, _, _, _⟩
    rcases S1 with ⟨_, _, _, _, _⟩
    cases hfree
    rfl
  restriction_plan := by
    intro E' S0 S1 hfree R
    rcases S0 with ⟨_, _, _, _, _⟩
    rcases S1 with ⟨_, _, _, _, _⟩
    cases hfree
    exact HEq.rfl

end PrivateHelpers

/- Copy the specified raw jet and whole plan. Transport coherence, numerical
bounds, coverage and responses on the same evaluations using the primitive
identity only on the coordinate domain. Keep the original numerical data.
Restriction then commutes with the copied plan at each fitted request. -/
/-- A primitive identity supplies the actual dispersal copy with all its
retained data and restriction laws.
Source: 04-calculus.tex:95–122; 10-terminal.tex:1031–1043. -/
theorem ChartDispersal.exists_primitiveIdentificationData
    (X : ChartDispersal A0 word0 array E)
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A0 word0 A1 word1) :
    Nonempty (X.PrimitiveIdentificationData A1 word1 hAgreement) := by
  exact ⟨mkPrimitiveIdentificationData X hAgreement⟩

/-- The retained primitive-identification construction on the original dispersal. -/
def ChartDispersal.reidentifyPrimitiveData (X : ChartDispersal A0 word0 array E)
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A0 word0 A1 word1) :
    X.PrimitiveIdentificationData A1 word1 hAgreement :=
  Classical.choice (X.exists_primitiveIdentificationData A1 word1 hAgreement)

/-- The actual identified dispersal selected by the retained construction. -/
def ChartDispersal.reidentifyPrimitive (X : ChartDispersal A0 word0 array E)
    (A1 : PrimitiveFlagMap model1 D) (word1 : List (Fin a))
    (hAgreement : PrimitiveJetAgreement A0 word0 A1 word1) :
    ChartDispersal A1 word1 array E :=
  (X.reidentifyPrimitiveData A1 word1 hAgreement).dispersal


section EvaluationTransport
variable {A1 : PrimitiveFlagMap model1 D} {word1 : List (Fin a)}
    (J : FlagRawJet A0 word0 array E) (hm : 0 < m)
    (agreement : PrimitiveJetAgreement A0 word0 A1 word1)

/-- Copy a full evaluation to the identified primitive, keeping its terminal,
raw and background determinations and every cutoff.
Source: 04-calculus.tex:95–109; 10-terminal.tex:1031–1043. -/
def FlagRawJet.identifyEvaluation {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (value : PacketEvaluation (J.toCore hm) T) :
    PacketEvaluation ((J.reidentifyPrimitive A1 word1 agreement).toCore hm) T :=
  reidEvToNew agreement value

/-- Recover the full original evaluation from the identified primitive.
The total real functions need agree only on the original coordinate domain.
Source: 04-calculus.tex:95–109; 10-terminal.tex:1031–1043. -/
def FlagRawJet.originalEvaluation {R : PacketRequest m n k b}
    {T : PacketTest F n b R}
    (value : PacketEvaluation ((J.reidentifyPrimitive A1 word1 agreement).toCore hm) T) :
    PacketEvaluation (J.toCore hm) T :=
  reidEvToOld agreement value

/-- Identifying and recovering a full evaluation loses no field. -/
theorem FlagRawJet.original_identifyEvaluation {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (value : PacketEvaluation (J.toCore hm) T) :
    J.originalEvaluation hm agreement (J.identifyEvaluation hm agreement value) = value := by
  cases value
  rfl

/-- Recovering and identifying a full evaluation loses no field. -/
theorem FlagRawJet.identify_originalEvaluation {R : PacketRequest m n k b}
    {T : PacketTest F n b R}
    (value : PacketEvaluation ((J.reidentifyPrimitive A1 word1 agreement).toCore hm) T) :
    J.identifyEvaluation hm agreement (J.originalEvaluation hm agreement value) = value := by
  cases value
  rfl

/-- Primitive identification preserves the full local re-evaluation contract,
including common-domain raw and cutoff jets.
Source: 04-calculus.tex:95–109,141–158. -/
theorem FlagRawJet.identifyReevaluation {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {seed output : PacketEvaluation (J.toCore hm) T}
    (h : ChartReevaluation J hm T seed output) :
    ChartReevaluation (J.reidentifyPrimitive A1 word1 agreement) hm T
      (J.identifyEvaluation hm agreement seed) (J.identifyEvaluation hm agreement output) := by
  exact ⟨h.lift, h.domain, h.raw_jet, h.background_jet, h.backgroundRaw_domain,
    h.backgroundRaw_jet, h.cutoff_domain, h.cutoff_jet, h.cutoff_overlap⟩

/-- The identified chart's local re-evaluation recovers the original contract.
Source: 04-calculus.tex:95–109,141–158. -/
theorem FlagRawJet.originalReevaluation {R : PacketRequest m n k b}
    {T : PacketTest F n b R}
    {seed output : PacketEvaluation ((J.reidentifyPrimitive A1 word1 agreement).toCore hm) T}
    (h : ChartReevaluation (J.reidentifyPrimitive A1 word1 agreement) hm T seed output) :
    ChartReevaluation J hm T
      (J.originalEvaluation hm agreement seed) (J.originalEvaluation hm agreement output) := by
  exact ⟨h.lift, h.domain, h.raw_jet, h.background_jet, h.backgroundRaw_domain,
    h.backgroundRaw_jet, h.cutoff_domain, h.cutoff_jet, h.cutoff_overlap⟩

/-- A retained jet identity supplies the full original re-evaluation at the
actual selected dispersal; it does not assert equality of the total cores.
Source: 04-calculus.tex:95–109,141–158; 10-terminal.tex:1031–1043. -/
theorem FlagRawJet.originalReevaluation_of_eq
    (identified : FlagRawJet A1 word1 array E)
    (jet : identified = J.reidentifyPrimitive A1 word1 agreement) (hm' : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (seed output : PacketEvaluation (identified.toCore hm') T)
    (h : ChartReevaluation identified hm' T seed output) :
    ∃ oldSeed oldOutput : PacketEvaluation (J.toCore hm) T,
      ChartReevaluation J hm T oldSeed oldOutput ∧
      oldSeed.terminalLift = seed.terminalLift ∧ oldOutput.terminalLift = output.terminalLift ∧
      oldSeed.lift = seed.lift ∧ oldOutput.lift = output.lift ∧
      oldSeed.domain = seed.domain ∧ oldOutput.domain = output.domain ∧
      HEq oldSeed.raw seed.raw ∧ HEq oldOutput.raw output.raw ∧
      oldSeed.backgroundRawDomain = seed.backgroundRawDomain ∧
      oldOutput.backgroundRawDomain = output.backgroundRawDomain ∧
      HEq oldSeed.backgroundRaw seed.backgroundRaw ∧ HEq oldOutput.backgroundRaw output.backgroundRaw ∧
      HEq oldSeed.cutoffDomain seed.cutoffDomain ∧ HEq oldOutput.cutoffDomain output.cutoffDomain ∧
      HEq oldSeed.cutoff seed.cutoff ∧ HEq oldOutput.cutoff output.cutoff := by
  subst identified
  exact ⟨J.originalEvaluation hm agreement seed, J.originalEvaluation hm agreement output,
    J.originalReevaluation hm agreement h, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl,
    rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end EvaluationTransport

end Hilbert16.OneRateLayers
