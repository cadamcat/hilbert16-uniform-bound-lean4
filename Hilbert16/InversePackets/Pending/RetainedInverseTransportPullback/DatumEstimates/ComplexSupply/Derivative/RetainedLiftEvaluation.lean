import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.LiftSamples
/-! # Root and background samples on derivative interpolants

Source: 04-calculus.tex:95–109,223–241,356–402,494–500.
-/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Use the full source evaluation for the differentiated root and retain
native background raw domains. Other main raws use representative saturation
and intersection with their original source domains. -/
def derivativeRetainedLiftEvaluation (K : DerivativeConstruction C S slot)
    (hroot : DerivativeRootSources K) (hcut : DerivativeCutoffSources K)
    {R O : PacketRequest m n k b} (h : (K.evaluationMap.prepare R).Refines O)
    {T : PacketTest F n b O} (source : PacketEvaluation C T) :
    PacketEvaluation K.core
      (T.weaken (PacketRequest.overlay_refines_right ((K.evaluationMap.refines R).trans h))) := by
  classical
  let old := derivativeLiftEvaluation K h source
  let native := K.evaluationMap.evaluateOverlay h source
  let domain := fun sign α => if α = PacketLabel.root m then source.domain sign α else old.domain sign α
  let raw : ∀ sign α, LiftedEvaluation (K.core.raw sign α) (domain sign α) T.input := fun sign α =>
    if ha : α = PacketLabel.root m then
      ha ▸ LiftedEvaluation.transport (hroot sign)
        (liftedJetEvaluation (source.raw sign (PacketLabel.root m)) [slot])
    else derivativeEvaluation_restrict (old.raw sign α) (by
      intro z hz
      simpa only [domain, if_neg ha] using hz)
  have hin : ∀ sign α, old.domain sign α ⊆ domain sign α := by
    intro sign α z hz
    dsimp only [domain]
    split_ifs with ha
    · exact hz.2
    · exact hz
  have hlift : ∀ sign α, (raw sign α).lift = (old.raw sign α).lift := by
    intro sign α
    dsimp only [raw]
    split_ifs with ha
    · subst α
      exact (LiftedEvaluation.transport_lift (hroot sign) _).trans
        (derivativeLiftEvaluation_atom_lift K hcut h source (.raw sign (PacketLabel.root m))).symm
    · rfl
  refine {
    domain := domain
    domain_open := ?_
    raw := raw
    coverageThreshold := old.coverageThreshold
    coverage_ready := old.coverage_ready
    requested_band := fun sign j α hα => (old.requested_band sign j α hα).trans (hin sign _)
    lift := old.lift
    root_lifts := old.root_lifts
    raw_lift := fun sign j α => (hlift sign _).trans (old.raw_lift sign j α)
    background := old.background
    logarithm := old.logarithm
    background_lift := old.background_lift
    logarithm_lift := old.logarithm_lift
    background_identity := old.background_identity
    logarithm_identity := old.logarithm_identity
    backgroundRawDomain := native.backgroundRawDomain
    backgroundRawDomain_open := native.backgroundRawDomain_open
    backgroundRaw := native.backgroundRaw
    backgroundRaw_lift := native.backgroundRaw_lift
    terminalLift := old.terminalLift
    raw_terminal_lift := fun sign ν => (hlift sign _).trans (old.raw_terminal_lift sign ν)
    backgroundRaw_terminal_lift := native.backgroundRaw_terminal_lift
    background_zero_prefix := native.background_zero_prefix
    background_zero_value := native.background_zero_value
    requested_domains := ?_
    cutoffDomain := old.cutoffDomain
    cutoff := old.cutoff }
  · intro sign α
    dsimp only [domain]
    split_ifs
    · exact source.domain_open sign α
    · exact old.domain_open sign α
  · intro u hu
    have ho := old.requested_domains u hu
    have hn := native.requested_domains u hu
    cases hb : u.backgroundNode with
    | none =>
      simp only [hb] at ho ⊢
      intro hg z hz
      exact hin u.sign u.label (ho hg hz)
    | some l =>
      simp only [hb] at hn ⊢
      intro hg z hz
      exact hn hg ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_left _ he)⟩

/-- Every atom retains the original source's determination. -/
theorem derivativeRetainedLiftEvaluation_atom_lift (K : DerivativeConstruction C S slot)
    (hroot : DerivativeRootSources K) (hcut : DerivativeCutoffSources K)
    {R O : PacketRequest m n k b} (h : (K.evaluationMap.prepare R).Refines O)
    {T : PacketTest F n b O} (source : PacketEvaluation C T) (a : PacketAtom K.core) :
    (a.evaluation (derivativeRetainedLiftEvaluation K hroot hcut h source)).lift =
      ((derivativeSourceAtom K a).evaluation source).lift := by
  classical
  cases a with
  | raw sign α =>
    by_cases ha : α = PacketLabel.root m
    · subst α
      simp only [derivativeRetainedLiftEvaluation, dif_pos rfl]
      exact LiftedEvaluation.transport_lift (hroot sign) _
    · simpa only [PacketAtom.evaluation, derivativeRetainedLiftEvaluation, dif_neg ha, derivativeEvaluation_restrict] using
        derivativeLiftEvaluation_atom_lift K hcut h source (.raw sign α)
  | backgroundRaw l sign α =>
    exact derivativeSourceAtom_lift K _ source (K.evaluationMap.evaluateOverlay h source)
      (K.evaluationMap.evaluateOverlay_lift h source) (derivativeForward_terminalLift K h source)
      (fun c => (derivativeForward_cutoff_source K hcut h source c).2) (.backgroundRaw l sign α)
  | background sign j l => exact derivativeLiftEvaluation_atom_lift K hcut h source (.background sign j l)
  | logarithm sign j l => exact derivativeLiftEvaluation_atom_lift K hcut h source (.logarithm sign j l)
  | cutoff c => exact derivativeLiftEvaluation_atom_lift K hcut h source (.cutoff c)

/-- Coverage and germ agreement for an actual non-root derivative raw on the
returned source. Source: 04-calculus.tex:128–138,223–235,356–402. -/
def DerivativeRawSampleAgreement (K : DerivativeConstruction C S slot)
    {R O W₀ : PacketRequest m n k b}
    (h : (K.evaluationMap.prepare R).Refines O)
    {T : PacketTest F n b O} {U₀ : PacketTest F n b W₀}
    (source : PacketEvaluation C T) (old : PacketEvaluation K.core U₀)
    (sign : Bool) (α : PacketLabel m) (z : ℂ) : Prop :=
  let raw := K.core.raw sign α
  let newTag := ((derivativeLiftEvaluation K h source).raw sign α).lift
  (z ∈ T.ordinary.domain ∩ T.path.domain →
    Nonempty (RepresentativeAt raw newTag (T.input z))) ∧
  ∀ (r : RepresentativeAt raw (old.raw sign α).lift (U₀.input z))
    (r' : RepresentativeAt raw newTag (T.input z)),
    raw.value r.representative =ᶠ[𝓝 (U₀.input z)] raw.value r'.representative

/-- A fixed source continuation provides the local derivative raw agreement
for the original admitted derivative evaluation. The original source and
the returned source are matched in the free path, target and common jets.
Source: 04-calculus.tex:128–138,223–235,356–402. -/
def DerivativeSelectedRawCoverage (D : PacketData C) (K : DerivativeConstruction C S slot)
    {O W : PacketRequest m n k b} {T : PacketTest F n b O} {U : PacketTest F n b W}
    (original : PacketEvaluation C U) (source : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (z : ℂ) : Prop :=
  ∀ {R W₀ : PacketRequest m n k b} (h : (K.evaluationMap.prepare R).Refines O)
    {U₀ : PacketTest F n b W₀} (old : PacketEvaluation K.core U₀) (hcut : DerivativeCutoffSources K),
    z ∈ old.domain sign α → T.input z = U₀.input z →
    TestsJetEquivalent D.coherenceOrder U T z →
    (old.raw sign α).lift = (original.raw sign α).lift →
    DerivativeRawSampleAgreement K h source old sign α z

/-- Two differently tagged representatives of the same original lifted
function still determine the same independent jets when their germs agree.
Source: 04-calculus.tex:95–109,223–235. -/
private theorem derivativeRootGerm_of_source {d : ℕ} {g f : LiftedFunction Tag d}
    {oldTag newTag : Tag} {x y : ComplexSpace d}
    (word : List (ComplexDerivativeSlot d)) (h : f = liftedIndependentJet g word)
    (r : RepresentativeAt f oldTag x) (s : RepresentativeAt f newTag y)
    (sourceGerm :
      ∀ (r : RepresentativeAt g oldTag x) (s : RepresentativeAt g newTag y),
        g.value r.representative =ᶠ[𝓝 x] g.value s.representative) :
    f.value r.representative =ᶠ[𝓝 x] f.value s.representative := by
  subst f
  exact complexIndependentJet_eventuallyEq
    (sourceGerm ⟨r.representative, r.contains, r.same_lift⟩
      ⟨s.representative, s.contains, s.same_lift⟩) word

private theorem derivativeCopiedAtom_function_eq (K : DerivativeConstruction C S slot)
    (a : PacketAtom K.core)
    (notRaw : ∀ sign α, a ≠ .raw sign α) :
    a.function = (derivativeSourceAtom K a).function := by
  cases a with
  | raw sign α => exact (notRaw sign α rfl).elim
  | backgroundRaw l sign α =>
    exact congrArg (fun A : Fin m → PacketAtlas Tag F n b => (A l).raw sign α)
      K.restriction.backgroundAtlas
  | background sign j l =>
    exact congrFun (congrFun (congrFun K.restriction.background sign) j) l
  | logarithm sign j l =>
    exact congrFun (congrFun (congrFun K.restriction.logarithm sign) j) l
  | cutoff c => exact K.cutoff_eq c

private theorem derivativeCopiedAtom_germ_of_source
    {g f : LiftedFunction Tag (n + k)} (function : f = g)
    {oldTag newTag : Tag} {x y : ComplexSpace (n + k)}
    (r : RepresentativeAt f oldTag x) (s : RepresentativeAt f newTag y)
    (sourceGerm :
      ∀ (r : RepresentativeAt g oldTag x) (s : RepresentativeAt g newTag y),
        g.value r.representative =ᶠ[𝓝 x] g.value s.representative) :
    f.value r.representative =ᶠ[𝓝 x] f.value s.representative := by
  subst f
  exact sourceGerm r s

/-- A representative at the returned derivative determination pays the
representative component of its saturated sample domain. -/
theorem derivativeRawSample_of_representative
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
    {slot : ComplexDerivativeSlot (n + k)}
    (K : DerivativeConstruction C S slot)
    {R O : PacketRequest m n k b}
    (h : (K.evaluationMap.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (z : ℂ)
    (base : z ∈ T.ordinary.domain ∩ T.path.domain)
    (source : z ∈ E.domain sign α)
    (rep : RepresentativeAt (K.core.raw sign α)
      ((derivativeLiftEvaluation K h E).raw sign α).lift (T.input z)) :
    z ∈ (derivativeLiftEvaluation K h E).domain sign α := by
  change z ∈ derivRawDomain (K.core.raw sign α)
    ((derivativeLiftEvaluation K h E).raw sign α).lift T ∩ E.domain sign α
  exact ⟨Set.mem_iUnion.mpr ⟨⟨rep.representative, rep.same_lift⟩, base, rep.contains⟩,
    source⟩

/-- The selected derivative evaluation inherits the source germs of copied atoms
and the differentiated root. The non-root raw uses matched coverage on its own
atlas. Source: 04-calculus.tex:95–109,128–138,223–235,356–402. -/
theorem derivativeRetainedLiftEvaluation_of_coverage (D : PacketData C)
    (K : DerivativeConstruction C S slot) (hcut : DerivativeCutoffSources K)
    (hbg : DerivativeBackgroundDomains K) (hroot : DerivativeRootSources K)
    {R O W W₀ : PacketRequest m n k b}
    (h : (K.evaluationMap.prepare R).Refines O)
    {T : PacketTest F n b O} {U : PacketTest F n b W} {U₀ : PacketTest F n b W₀}
    (source : PacketEvaluation C T) (original : PacketEvaluation C U)
    (old : PacketEvaluation K.core U₀) (a : PacketAtom K.core) {z : ℂ}
    (coverage : ∀ sign α, a = .raw sign α → α ≠ PacketLabel.root m →
      DerivativeRawSampleAgreement K h source old sign α z)
    (sourceDomain : z ∈ (derivativeSourceAtom K a).domain source)
    (input : T.input z = U₀.input z)
    (jets : TestsJetEquivalent D.coherenceOrder U T z)
    (originalTag : (a.evaluation old).lift = ((derivativeSourceAtom K a).evaluation original).lift)
    (sourceGerms :
      let u := derivativeSourceAtom K a
      ∀ (r : RepresentativeAt u.function (u.evaluation original).lift (U.input z))
        (r' : RepresentativeAt u.function (u.evaluation source).lift (T.input z)),
        u.function.value r.representative =ᶠ[𝓝 (U.input z)] u.function.value r'.representative) :
    let out := derivativeRetainedLiftEvaluation K hroot hcut h source
    ((∀ sign α, a = .raw sign α → α ≠ PacketLabel.root m →
        z ∈ T.ordinary.domain ∩ T.path.domain) → z ∈ a.domain out) ∧
    ∀ (r : RepresentativeAt a.function (a.evaluation old).lift (U₀.input z))
      (r' : RepresentativeAt a.function (a.evaluation out).lift (T.input z)),
      a.function.value r.representative =ᶠ[𝓝 (U₀.input z)] a.function.value r'.representative := by
  dsimp only
  let out := derivativeRetainedLiftEvaluation K hroot hcut h source
  let u := derivativeSourceAtom K a
  have sourceInput : T.input z = U.input z := by
    simp only [PacketTest.input, jets.1, jets.2.1]
  have atOriginal : U₀.input z = U.input z := input.symm.trans sourceInput
  have returnedTag : (a.evaluation out).lift = (u.evaluation source).lift :=
    derivativeRetainedLiftEvaluation_atom_lift K hroot hcut h source a
  have compare :
      ∀ (r : RepresentativeAt u.function (a.evaluation old).lift (U₀.input z))
        (r' : RepresentativeAt u.function (a.evaluation out).lift (T.input z)),
        u.function.value r.representative =ᶠ[𝓝 (U₀.input z)] u.function.value r'.representative := by
    intro r r'
    rw [show 𝓝 (U₀.input z) = 𝓝 (U.input z) from congrArg nhds atOriginal]
    exact sourceGerms
      ⟨r.representative, atOriginal ▸ r.contains, r.same_lift.trans originalTag⟩
      ⟨r'.representative, r'.contains, r'.same_lift.trans returnedTag⟩
  have copiedGerm (notRaw : ∀ sign α, a ≠ .raw sign α)
      (r : RepresentativeAt a.function (a.evaluation old).lift (U₀.input z))
      (r' : RepresentativeAt a.function (a.evaluation out).lift (T.input z)) :
      a.function.value r.representative =ᶠ[𝓝 (U₀.input z)] a.function.value r'.representative :=
    derivativeCopiedAtom_germ_of_source (derivativeCopiedAtom_function_eq K a notRaw) r r' compare
  classical
  cases a with
  | raw sign α =>
    by_cases root : α = PacketLabel.root m
    · subst α
      refine ⟨fun _ => ?_, fun r r' => derivativeRootGerm_of_source [slot] (hroot sign) r r' compare⟩
      simpa only [PacketAtom.domain, derivativeSourceAtom, derivativeRetainedLiftEvaluation, ite_true]
        using sourceDomain
    · have data := coverage sign α rfl root
      refine ⟨fun base => ?_, fun r r' => ?_⟩
      · have hb := base sign α rfl root
        obtain ⟨rep⟩ := data.1 hb
        have hd := derivativeRawSample_of_representative K h source sign α z hb sourceDomain rep
        simpa only [PacketAtom.domain, derivativeRetainedLiftEvaluation, ite_eq_right root] using hd
      · have sameTag : ((PacketAtom.raw sign α).evaluation out).lift =
            ((derivativeLiftEvaluation K h source).raw sign α).lift := by
          simp only [out, PacketAtom.evaluation, derivativeRetainedLiftEvaluation,
            dite_eq_right root, derivativeEvaluation_restrict]
        exact data.2 r ⟨r'.representative, r'.contains, r'.same_lift.trans sameTag⟩
  | backgroundRaw l sign α =>
    refine ⟨fun _ => ?_, copiedGerm (by intro s label heq; cases heq)⟩
    change z ∈ (K.evaluationMap.evaluateOverlay h source).backgroundRawDomain l sign α
    rw [show (K.evaluationMap.evaluateOverlay h source).backgroundRawDomain l sign α =
        source.backgroundRawDomain l sign α from hbg R _ h T source l sign α]
    exact sourceDomain
  | background sign j _ | logarithm sign j _ =>
    refine ⟨fun _ => ?_, copiedGerm (by intro s label heq; cases heq)⟩
    exact T.mem_weaken_domain_of_backstep
      (PacketRequest.overlay_refines_right ((K.evaluationMap.refines R).trans h))
      rfl (sign := sign) (j := j) sourceDomain
  | cutoff c =>
    refine ⟨fun _ => ?_, copiedGerm (by intro s label heq; cases heq)⟩
    change z ∈ (K.evaluationMap.evaluateOverlay h source).cutoffDomain c
    rw [(derivativeForward_cutoff_source K hcut h source c).1]
    exact sourceDomain

end Hilbert16.InversePackets.DatumEstimates
