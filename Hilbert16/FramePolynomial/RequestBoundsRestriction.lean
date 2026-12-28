import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-!
# Restriction of numerical packet bounds to smaller requests

The restricted family keeps the original source mechanisms, costs,
normalizations and threshold events while dropping unrequested data.
Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:34–39,59–63,95–127.
-/

noncomputable section

namespace Hilbert16.Blueprint.RequestBoundsRestriction

/-- A smaller request has its labels, domain uses, derivative words, transitions and normalizations
among those of a larger request it refines. -/
theorem refines_labels {m n k : ℕ} {b : Space n} {S Q : PacketRequest m n k b}
    (h : S.Refines Q) : S.labels ⊆ Q.labels :=
  h.1

theorem refines_derivatives {m n k : ℕ} {b : Space n} {S Q : PacketRequest m n k b}
    (h : S.Refines Q) : S.derivatives ⊆ Q.derivatives :=
  h.2.2.1

theorem refines_uses {m n k : ℕ} {b : Space n} {S Q : PacketRequest m n k b}
    (h : S.Refines Q) : ∀ u ∈ S.domainUses, u ∈ Q.domainUses :=
  h.2.2.2.1

theorem refines_backstep {m n k : ℕ} {b : Space n} {S Q : PacketRequest m n k b}
    (h : S.Refines Q) : S.backstep ≤ Q.backstep :=
  h.2.2.2.2.2.2.2.2.2.2.1

theorem refines_transitions {m n k : ℕ} {b : Space n} {S Q : PacketRequest m n k b}
    (h : S.Refines Q) : ∀ t ∈ S.transitions, t ∈ Q.transitions :=
  h.2.2.2.2.2.2.1

theorem refines_normalizations {m n k : ℕ} {b : Space n} {S Q : PacketRequest m n k b}
    (h : S.Refines Q) : S.normalizations ⊆ Q.normalizations :=
  h.2.2.2.2.2.2.2.1

theorem requestedBackgroundLabel_refines {m n k : ℕ} {b : Space n}
    {S Q : PacketRequest m n k b} (h : S.Refines Q) {sign : Bool} {j : Fin m} {α : Space j.val}
    {l : Fin m} (hreq : RequestedBackgroundLabel S sign j α l) :
    RequestedBackgroundLabel Q sign j α l := by
  obtain ⟨u, hu, hsign, hnode, hlabel⟩ := hreq
  exact ⟨u, refines_uses h u hu, hsign, hnode, hlabel⟩

theorem requestedMainLabel_refines {m n k : ℕ} {b : Space n}
    {S Q : PacketRequest m n k b} (h : S.Refines Q) {sign : Bool} {α : PacketLabel m}
    (hl : S.RequestedMainLabel sign α) : Q.RequestedMainLabel sign α := by
  rcases hl with hl | ⟨v, hv, hrest⟩
  · exact Or.inl (refines_labels h hl)
  · exact Or.inr ⟨v, refines_uses h v hv, hrest⟩

theorem requestedBackgroundTransition_refines {m n k : ℕ} {b : Space n}
    {S Q : PacketRequest m n k b} (h : S.Refines Q) {l : Fin m} {sign : Bool} {j : Fin m}
    {α : Space j.val} {t : TransitionRequest m}
    (hreq : RequestedBackgroundTransition S l sign j α t) :
    RequestedBackgroundTransition Q l sign j α t := by
  obtain ⟨hm, v, hv, hrest⟩ := hreq
  exact ⟨hm, v, refines_uses h v hv, hrest⟩

theorem requestedSourceObject_refines {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {S Q : PacketRequest m n k b} (h : S.Refines Q)
    {sign : Bool} {j : Fin m} {a : PacketAtom C} (ha : RequestedSourceObject S sign j a) :
    RequestedSourceObject Q sign j a := by
  rcases ha with ⟨α, rfl, hlabel⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hbackground⟩
  · exact Or.inl ⟨α, rfl, requestedMainLabel_refines h hlabel⟩
  · exact Or.inr (Or.inl ⟨l, rfl⟩)
  · exact Or.inr (Or.inr ⟨l, α, rfl, requestedBackgroundLabel_refines h hbackground⟩)

section Demands

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R R' S Q : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b R'}

/-- A main demand of a smaller request is one of the larger request, at the same occurrence.
Source: 03-separation.tex:91–147 and 04-calculus.tex:34–39,95–109. -/
theorem mainDemandAt_refines (h : S.Refines Q)
    (hown : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (hd : U.MainDemandAt S sign α z) :
    T.MainDemandAt Q sign α z := by
  rcases PacketTest.mainDemandAt_mono (T := T) hown hd with
    ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hrest⟩
  · exact Or.inl ⟨j, p, hα, refines_labels h hl, hz⟩
  · exact Or.inr ⟨v, refines_uses h v hv, hrest⟩

/-- A loss demand of a smaller request is one of the larger request. -/
theorem mainLossDemandAt_refines (h : S.Refines Q)
    (hown : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (hd : U.MainLossDemandAt S sign α z) :
    T.MainLossDemandAt Q sign α z := by
  rcases hd with hd | ⟨ht, hl⟩
  · exact Or.inl (mainDemandAt_refines h hown hd)
  · exact Or.inr ⟨ht, refines_labels h hl⟩

/-- A background demand of a smaller request is one of the larger request. -/
theorem backgroundDemandAt_refines (h : S.Refines Q)
    (hown : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    {l : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : U.BackgroundDemandAt S l sign α z) : T.BackgroundDemandAt Q l sign α z := by
  obtain ⟨v, hv, hrest⟩ := PacketTest.backgroundDemandAt_mono (T := T) hown hd
  exact ⟨v, refines_uses h v hv, hrest⟩

/-- The window of a smaller request on the same anchor and path lies in that of the larger one,
whose backstep is at least as large. -/
theorem inWindow_refines {T : PacketTest F n b Q} {U : PacketTest F n b S} (h : S.Refines Q)
    (hanchor : T.workingAnchor ≤ U.workingAnchor) (hpath : U.path = T.path)
    {H : RateThreshold m} {u : ℝ} (hw : U.InWindow H u) : T.InWindow H u :=
  ⟨(sub_le_sub hanchor (refines_backstep h)).trans hw.1, hpath ▸ hw.2⟩

/-- Coverage of the larger request covers the smaller one. -/
theorem coverAt_refines {T : PacketTest F n b Q} {U : PacketTest F n b S} (h : S.Refines Q)
    (hown : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    {domain : Bool → PacketLabel m → Set ℂ} {background : Fin m → Bool → PacketLabel m → Set ℂ}
    {z : ℂ} (hc : T.CoverAt domain background z) : U.CoverAt domain background z :=
  ⟨fun sign α hd => hc.1 sign α (mainDemandAt_refines h hown hd),
    fun v hv l hl ho hz => hc.2 v (refines_uses h v hv) l hl ho (hown _ _ _ hz)⟩

/-- The paid region of a source of a smaller request lies in that of the larger request. -/
theorem sourceRegion_refines {C : PacketCore Tag F n b} {T : PacketTest F n b Q}
    {U : PacketTest F n b S} (h : S.Refines Q)
    (hown : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r)
    (hanchor : T.workingAnchor ≤ U.workingAnchor) {H H' : RateThreshold m}
    (hready : ∀ u, H'.Ready U.path u → H.Ready T.path u) {sign : Bool} {j : Fin m}
    {a : PacketAtom C} : U.sourceRegion H' sign j a ⊆ T.sourceRegion H sign j a := by
  intro z hz
  refine ⟨PacketTest.admittedRegion_mono (hown _ _ _)
    (sub_le_sub hanchor (refines_backstep h)) hready hz.1, ?_⟩
  have hd := hz.2
  cases a with
  | raw sign α => exact mainDemandAt_refines h hown hd
  | backgroundRaw l sign α => exact backgroundDemandAt_refines h hown hd
  | background => trivial
  | logarithm => trivial
  | cutoff => trivial

end Demands

/-- Forgetting demands does not change the domains of the atoms. -/
theorem refinedEval_domain {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} (E : PacketEvaluation C T) (h : R.Refines O)
    (hB : R.backstep = O.backstep) (a : PacketAtom C) :
    a.domain (E.weaken h) = a.domain E := by
  cases a with
  | background sign j l =>
    show ((T.weaken h).geometry.room sign j).domain = (T.geometry.room sign j).domain
    rw [T.weaken_room_of_backstep h hB]
  | logarithm sign j l =>
    show ((T.weaken h).geometry.room sign j).domain = (T.geometry.room sign j).domain
    rw [T.weaken_room_of_backstep h hB]
  | _ => rfl

/-- Forgetting demands does not change the lifts of the atoms. -/
theorem refinedEval_lift {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} (E : PacketEvaluation C T) (h : R.Refines O) (a : PacketAtom C) :
    (a.evaluation (E.weaken h)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

/-- Forgetting demands does not change the independent jets of the atoms. -/
theorem refinedEval_jet {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} (E : PacketEvaluation C T) (h : R.Refines O) (a : PacketAtom C)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (a.evaluation (E.weaken h)).jet word z = (a.evaluation E).jet word z := by
  cases a <;> rfl

/-- Forgetting demands at the same backstep does not change the regions of the source
mechanisms. -/
theorem refinedRegion {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} {j : Fin m} (E : PacketEvaluation C T) (h : R.Refines O)
    (hB : R.backstep = O.backstep) (sign : Bool) (s : SourceMechanism C j) :
    s.region (E.weaken h) sign = s.region E sign := by
  cases s with
  | join i _ =>
    show ((T.weaken h).geometry.room sign i).collar = (T.geometry.room sign i).collar
    rw [T.weaken_room_of_backstep h hB]
  | cutoff => rfl

/-- A safe column of a larger request is safe for a smaller one with the same window constant
and backstep. -/
theorem safeColumn_refines {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {S Q : PacketRequest m n k b} (h : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hback : S.backstep = Q.backstep) {T : PacketTest F n b Q}
    {E : PacketEvaluation C T} {H : RateThreshold m} {K u : ℝ} (c : SafeColumn E H K u) :
    SafeColumn (E.weaken h) H K u where
  growth := fun sign j α word hword z hz hre hwin hdem =>
    c.growth sign j α word (refines_derivatives h hword) z
      (by first | (rw [T.weaken_room_of_backstep h hback] at hz; exact hz) | exact hz) hre
      ⟨(sub_le_sub_left (refines_backstep h) _).trans hwin.1, hwin.2⟩
      (mainDemandAt_refines h (T.ownerRegion_weaken_subset h) hdem)
  entering := fun sign j hpos α hexception word hword z hz₁ hz₂ hwin hdem hwindow =>
    c.entering sign j hpos α hexception word
      (refines_derivatives h hword) z (by first | (rw [T.weaken_room_of_backstep h hback] at hz₁; exact hz₁) | exact hz₁)
      (by first | (rw [T.weaken_room_of_backstep h hback] at hz₂; exact hz₂) | exact hz₂)
      ⟨(sub_le_sub_left (refines_backstep h) _).trans hwin.1, hwin.2⟩
      (mainDemandAt_refines h (T.ownerRegion_weaken_subset h) hdem) (by rw [hcw] at hwindow; exact hwindow)
  background_growth := fun sign j α l hlabel word hword z hz hre hwin hdem =>
    c.background_growth sign j α l (requestedBackgroundLabel_refines h hlabel) word
      (refines_derivatives h hword) z (by first | (rw [T.weaken_room_of_backstep h hback] at hz; exact hz) | exact hz) hre
      ⟨(sub_le_sub_left (refines_backstep h) _).trans hwin.1, hwin.2⟩
      (backgroundDemandAt_refines h (T.ownerRegion_weaken_subset h) hdem)
  background_entering := fun sign j hpos α l hlabel hexception word hword z hz₁ hz₂ hwin hdem hwindow =>
    c.background_entering sign j hpos α l (requestedBackgroundLabel_refines h hlabel) hexception
      word (refines_derivatives h hword) z (by first | (rw [T.weaken_room_of_backstep h hback] at hz₁; exact hz₁) | exact hz₁)
      (by first | (rw [T.weaken_room_of_backstep h hback] at hz₂; exact hz₂) | exact hz₂)
      ⟨(sub_le_sub_left (refines_backstep h) _).trans hwin.1, hwin.2⟩
      (backgroundDemandAt_refines h (T.ownerRegion_weaken_subset h) hdem) (by rw [hcw] at hwindow; exact hwindow)

/-- Retarget a formula evaluation along equal inputs, equal domains and equal lifts, on a smaller
set. -/
def formulaEvaluation_retarget {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} {U : PacketTest F n b R}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    {f : PacketFormula C} {D D' : Set ℂ} (FE : FormulaEvaluation E f D)
    (hinput : U.input = T.input)
    (hdomain : ∀ (a : PacketAtom C), a.domain E' = a.domain E)
    (hlift : ∀ (a : PacketAtom C), (a.evaluation E').lift = (a.evaluation E).lift)
    (hD : D' ⊆ D) :
    FormulaEvaluation E' f D' where
  atom_domains := fun a ha => by
    rw [hdomain a]
    exact hD.trans (FE.atom_domains a ha)
  jet := FE.jet
  local_formula := fun z hz => by
    obtain ⟨W, v, hW, hzW, hreps, hregular, hjet⟩ := FE.local_formula z (hD hz)
    refine ⟨W, v, hW, ?_, ?_, hregular, ?_⟩
    · simpa [hinput] using hzW
    · intro a ha
      obtain ⟨r, htag, hsubset, heq⟩ := hreps a ha
      exact ⟨r, htag.trans (hlift a).symm, hsubset, heq⟩
    · intro word
      simpa [hinput] using hjet word

/-- Two weakenings of a family to requests with the same backstep have the same rooms. -/
private theorem weaken_family_room_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) (hQO : Q.Refines O) (hSO : S.Refines O)
    (hSQ : S.Refines Q) (htQ : Q.taylorOrder = O.taylorOrder)
    (htS : S.taylorOrder = O.taylorOrder) (hback : S.backstep = Q.backstep) (i : ι) :
    ((A.weaken hSO htS).test i).geometry.room = ((A.weaken hQO htQ).test i).geometry.room :=
  funext fun sign => funext fun j =>
    ((A.test i).weaken hQO).weaken_room_of_backstep hSQ hback sign j

/-- Two weakenings of a family to requests with the same backstep have the same common start. -/
private theorem weaken_family_commonStart_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) (hQO : Q.Refines O) (hSO : S.Refines O)
    (hSQ : S.Refines Q) (htQ : Q.taylorOrder = O.taylorOrder)
    (htS : S.taylorOrder = O.taylorOrder) (hback : S.backstep = Q.backstep) (i : ι) :
    ((A.weaken hSO htS).test i).geometry.commonStart =
      ((A.weaken hQO htQ).test i).geometry.commonStart :=
  ((A.test i).weaken hQO).weaken_commonStart_of_backstep hSQ hback

/-- Weakening the requested demands at the same backstep leaves every loss domain unchanged. -/
private theorem lossDomain_unweaken {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} (E : PacketEvaluation C T) (h : R.Refines O)
    (hB : R.backstep = O.backstep) (sign : Bool) (α : PacketLabel m) :
    (E.weaken h).lossDomain sign α = E.lossDomain sign α := by
  unfold PacketEvaluation.lossDomain
  split_ifs with hα
  · rw [T.weaken_room_of_backstep h hB]
    rfl
  · rfl

/-- Public form of `weaken_family_room_eq`: two weakenings at the same backstep have the same
rooms. -/
theorem family_room_eq_of_backstep {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) (hQO : Q.Refines O) (hSO : S.Refines O)
    (hSQ : S.Refines Q) (htQ : Q.taylorOrder = O.taylorOrder)
    (htS : S.taylorOrder = O.taylorOrder) (hback : S.backstep = Q.backstep) (i : ι) :
    ((A.weaken hSO htS).test i).geometry.room = ((A.weaken hQO htQ).test i).geometry.room :=
  weaken_family_room_eq A hQO hSO hSQ htQ htS hback i

/-- Public form of `lossDomain_unweaken`. -/
theorem lossDomain_weaken_of_backstep {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} (E : PacketEvaluation C T) (h : R.Refines O)
    (hB : R.backstep = O.backstep) (sign : Bool) (α : PacketLabel m) :
    (E.weaken h).lossDomain sign α = E.lossDomain sign α :=
  lossDomain_unweaken E h hB sign α

/-- The factor and cross-clause transfers below all have this shape: a restricted family is
weakened to a smaller request `S` of `Q`, which refines `O` in the same way as `Q`. -/
theorem joinFactorsBoundedAt_refines {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    {htQ : Q.taylorOrder = O.taylorOrder} (htS : S.taylorOrder = O.taylorOrder)
    (hback : S.backstep = Q.backstep)
    {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)} {i : ι} {j : Fin m} {z : ℂ}
    {V : ℝ} (h : JoinFactorsBoundedAt (A.weaken hQO htQ) E i j z V) :
    JoinFactorsBoundedAt (A.weaken hSO htS) (fun i => (E i).weaken hSQ) i j z V :=
  ⟨fun sign l α hjl hd word hw hz hdom => h.1 sign l α hjl
      (mainDemandAt_refines hSQ (((A.weaken hQO htQ).test i).ownerRegion_weaken_subset hSQ) hd) word (refines_derivatives hSQ hw)
      ((A.test i).weaken_domain_mono hSO hQO hback.le hz)
      hdom,
    fun sign l α l' hjl hl' word hw hz hd hdom => h.2.1 sign l α l' hjl
      (requestedBackgroundLabel_refines hSQ hl') word (refines_derivatives hSQ hw)
      ((A.test i).weaken_domain_mono hSO hQO hback.le hz)
      (backgroundDemandAt_refines hSQ (((A.weaken hQO htQ).test i).ownerRegion_weaken_subset hSQ) hd) hdom,
    fun sign l l' hjl word hw hz => h.2.2.1 sign l l' hjl word (refines_derivatives hSQ hw)
      ((A.test i).weaken_domain_mono hSO hQO hback.le hz),
    fun sign l l' hjl hll hz => h.2.2.2 sign l l' hjl hll
      ((A.test i).weaken_domain_mono hSO hQO hback.le hz)⟩

/-- Restriction of the uniform bounds of a family to a smaller request `S` of `Q`, on the same
family: constants, thresholds, jets, sources and transitions are those of `Q`, with the members
that the smaller request requests. Safe columns use the same interval length and window constant. -/
def restrictUniform {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength) (hback : S.backstep = Q.backstep)
    {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E) :
    UniformPacketBounds (A.weaken hSO htS) (fun i => (E i).weaken hSQ) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  coverage := fun i z hwin =>
    coverAt_refines hSQ (((A.weaken hQO htQ).test i).ownerRegion_weaken_subset hSQ)
      (B.coverage i z (inWindow_refines hSQ le_rfl rfl hwin))
  comparisons_diverge := B.comparisons_diverge
  raw_growth := fun i sign j α word hword z hz =>
    B.raw_growth i sign j α word (refines_derivatives hSQ hword) z
      ⟨⟨⟨(A.test i).weaken_domain_mono hSO hQO hback.le hz.1.1.1, hz.1.1.2⟩, inWindow_refines hSQ le_rfl rfl hz.1.2⟩,
        mainDemandAt_refines hSQ (((A.weaken hQO htQ).test i).ownerRegion_weaken_subset hSQ) hz.2⟩
  side_growth := fun i sign j α word hword z hz hdem =>
    B.side_growth i sign j α word (refines_derivatives hSQ hword) z
      ⟨(A.test i).weaken_fringe_mono hSO hQO hback.le hz.1, inWindow_refines hSQ le_rfl rfl hz.2⟩
      (mainDemandAt_refines hSQ (((A.weaken hQO htQ).test i).ownerRegion_weaken_subset hSQ) hdem)
  background_raw_growth := fun i sign j α l hlabel word hword z hz hwin hdem =>
    B.background_raw_growth i sign j α l (requestedBackgroundLabel_refines hSQ hlabel) word
      (refines_derivatives hSQ hword) z (by rw [weaken_family_room_eq A hQO hSO hSQ htQ htS hback i] at hz; exact hz) (inWindow_refines hSQ le_rfl rfl hwin)
      (backgroundDemandAt_refines hSQ (((A.weaken hQO htQ).test i).ownerRegion_weaken_subset hSQ) hdem)
  background_raw_side := fun i sign j α l hlabel word hword z hz hwin hdem =>
    B.background_raw_side i sign j α l (requestedBackgroundLabel_refines hSQ hlabel) word
      (refines_derivatives hSQ hword) z (by rw [weaken_family_room_eq A hQO hSO hSQ htQ htS hback i] at hz; exact hz) (inWindow_refines hSQ le_rfl rfl hwin)
      (backgroundDemandAt_refines hSQ (((A.weaken hQO htQ).test i).ownerRegion_weaken_subset hSQ) hdem)
  background_jets := by
    obtain ⟨K, hK⟩ := B.background_jets
    exact ⟨K, fun i sign j l word hword z hz hready =>
      hK i sign j l word (refines_derivatives hSQ hword) z (by first | (rw [weaken_family_room_eq A hQO hSO hSQ htQ htS hback _] at hz; exact hz) | exact hz) hready⟩
  safe_columns := by
    intro i a ha hready
    obtain ⟨u, hu, c⟩ := B.safe_columns i a
      (by rw [← weaken_family_commonStart_eq A hQO hSO hSQ htQ htS hback i]; exact ha) (fun u hu' => hready u (hsil ▸ hu'))
    exact ⟨u, hsil ▸ hu, safeColumn_refines hSQ hcw hback c⟩
  transition := fun t ht => by
    let old := B.transition t (refines_transitions hSQ t ht)
    exact {
      truncation := old.truncation
      truncation_terms := old.truncation_terms
      evaluation := fun i => formulaEvaluation_retarget
        (old.evaluation i) rfl
        (refinedEval_domain (E i) hSQ hback) (refinedEval_lift (E i) hSQ)
        (fun _ hz => ⟨(A.test i).weaken_fringe_mono hSO hQO hback.le hz.1, inWindow_refines hSQ le_rfl rfl hz.2⟩)
      estimate := fun i word hword z hz =>
        old.estimate i word (refines_derivatives hSQ hword) z
          ⟨(A.test i).weaken_fringe_mono hSO hQO hback.le hz.1, inWindow_refines hSQ le_rfl rfl hz.2⟩
    }
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := fun i sign j h l z hz hready =>
    B.background_join i sign j h l z (by rw [weaken_family_room_eq A hQO hSO hSQ htQ htS hback _] at hz; exact hz) hready
  background_fringe := fun i sign j h l z hz hready =>
    B.background_fringe i sign j h l z (by rw [weaken_family_room_eq A hQO hSO hSQ htQ htS hback _] at hz; exact hz) hready
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := fun i sign j a ha word hword direction => by
    let old := B.sources i sign j a (requestedSourceObject_refines hSQ ha) word
      (refines_derivatives hSQ hword) direction
    refine {
      count := old.count
      source := fun q => {
        mechanism := (old.source q).mechanism
        value := (old.source q).value
        support := fun z hz =>
          (congrArg (fun R : Set ℂ => z ∈ R)
            (refinedRegion (E i) hSQ hback sign (old.source q).mechanism)).mpr ((old.source q).support hz)
        cost := (old.source q).cost
        costLower := (old.source q).costLower
        costLower_positive := (old.source q).costLower_positive
        cost_comparison := fun z hz => (old.source q).cost_comparison z (by rw [weaken_family_room_eq A hQO hSO hSQ htQ htS hback _] at hz; exact hz)
        cost_positive := fun z hz => (old.source q).cost_positive z (by rw [weaken_family_room_eq A hQO hSO hSQ htQ htS hback _] at hz; exact hz)
        prefactor := (old.source q).prefactor
        prefactor_positive := (old.source q).prefactor_positive
        precision := (old.source q).precision
        precision_positive := (old.source q).precision_positive
        estimate := fun z hz => (old.source q).estimate z (by rw [weaken_family_room_eq A hQO hSO hSQ htQ htS hback _] at hz; exact hz)
      }
      atom_domain := fun z hz =>
        (congrArg (fun R : Set ℂ => z ∈ R) (refinedEval_domain (E i) hSQ hback a)).mpr
          (old.atom_domain (sourceRegion_refines hSQ (((A.weaken hQO htQ).test i).ownerRegion_weaken_subset hSQ) le_rfl
            (fun _ hu => hu) hz))
      exact_sum := by
        intro z hz
        have hdefect : liftedDefect (a.evaluation ((E i).weaken hSQ)) word direction z =
            liftedDefect (a.evaluation (E i)) word direction z := by
          cases direction with
          | independent j0 =>
            simp only [liftedDefect]
            rw [refinedEval_jet (E i) hSQ a ((j0, true) :: word) z,
              refinedEval_jet (E i) hSQ a ((j0, false) :: word) z]
          | path =>
            simp only [liftedDefect]
            have hfun : (a.evaluation ((E i).weaken hSQ)).jet word =
                (a.evaluation (E i)).jet word :=
              funext (refinedEval_jet (E i) hSQ a word)
            rw [hfun]
        exact hdefect.trans (old.exact_sum z (sourceRegion_refines hSQ (((A.weaken hQO htQ).test i).ownerRegion_weaken_subset hSQ)
          le_rfl (fun _ hu => hu) hz))
      root_count := old.root_count
    }
  source_count := fun i sign j a ha word hword direction =>
    B.source_count i sign j a (requestedSourceObject_refines hSQ ha) word
      (refines_derivatives hSQ hword) direction
  source_precision := fun i sign j a ha word hword direction q =>
    B.source_precision i sign j a (requestedSourceObject_refines hSQ ha) word
      (refines_derivatives hSQ hword) direction q
  source_prefactor := fun i sign j a ha word hword direction q =>
    B.source_prefactor i sign j a (requestedSourceObject_refines hSQ ha) word
      (refines_derivatives hSQ hword) direction q
  source_cost_lower := fun i sign j a ha word hword direction q =>
    B.source_cost_lower i sign j a (requestedSourceObject_refines hSQ ha) word
      (refines_derivatives hSQ hword) direction q

/-- The source index of the restricted bounds, read back as an index of the original bounds. -/
def restrictIndex {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength) (hback : S.backstep = Q.backstep)
    {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E)
    (s : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS B)) :
    PacketSourceIndex B.toUniformPacketBounds where
  member := s.member
  sign := s.sign
  band := s.band
  atom := s.atom
  requested := requestedSourceObject_refines hSQ s.requested
  word := s.word
  word_requested := refines_derivatives hSQ s.word_requested
  direction := s.direction
  index := s.index

/-- The paid points of a restricted source are paid points of the original source, since the
smaller request demands less on a window no larger. -/
theorem restrictIndex_active {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength) (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E)
    (src : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS B)) :
    src.active ⊆ (restrictIndex A hSO hSQ hcw hsil hback htS B src).active :=
  fun _ hz => ⟨sourceRegion_refines hSQ (((A.weaken hQO htQ).test src.member).ownerRegion_weaken_subset hSQ) le_rfl (fun _ hu => hu) hz.1, hz.2⟩

private def restrictFixedSourceData {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength) (hback : S.backstep = Q.backstep)
    {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E) :
    FixedSourceLossData (A.weaken hSO htS) (fun i => (E i).weaken hSQ)
      (restrictUniform A hSO hSQ hcw hsil hback htS B) :=
  {
    normalization := fun i sign r hr =>
      formulaEvaluation_retarget (B.normalization i sign r (refines_normalizations hSQ hr)) rfl
        (refinedEval_domain (E i) hSQ hback) (refinedEval_lift (E i) hSQ)
        (fun z hz => (by first | (rw [weaken_family_room_eq A hQO hSO hSQ htQ htS hback _] at hz; exact hz) | exact hz))
    joinWeight := B.joinWeight
    joinWeight_nonnegative := B.joinWeight_nonnegative
    joinReserve := B.joinReserve
    joinReserve_positive := B.joinReserve_positive
    joinReserve_lt_one := B.joinReserve_lt_one
    join_precision_room := fun s j hjoin =>
      B.join_precision_room (restrictIndex A hSO hSQ hcw hsil hback htS B s) j hjoin
  }

private theorem restrictSourceLossBounds {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength) (hback : S.backstep = Q.backstep)
    {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E)
    {eta K : ℝ} {H : RateThreshold m}
    (hB : NumericalSourceLossBounds (A.weaken hQO htQ) E B.toUniformPacketBounds
      B.fixedSourceLossData eta K H) :
    NumericalSourceLossBounds (A.weaken hSO htS) (fun i => (E i).weaken hSQ)
      (restrictUniform A hSO hSQ hcw hsil hback htS B)
      (restrictFixedSourceData A hSO hSQ hcw hsil hback htS B) eta K H := by
  have hact := restrictIndex_active A hSO hSQ hcw hsil hback htS B
  refine {
    cost_large := fun src z hz hr =>
      hB.cost_large (restrictIndex A hSO hSQ hcw hsil hback htS B src) z (hact src hz) hr
    cutoff_raw_loss := fun s hjoin sign α word hword z hz hready hdem hzdom =>
      hB.cutoff_raw_loss (restrictIndex A hSO hSQ hcw hsil hback htS B s) hjoin sign α
        word (refines_derivatives hSQ hword) z (hact s hz) hready
        (mainLossDemandAt_refines hSQ (((A.weaken hQO htQ).test s.member).ownerRegion_weaken_subset hSQ) hdem)
        ((lossDomain_unweaken (E s.member) hSQ hback sign α) ▸ hzdom)
    cutoff_background_raw_loss :=
      fun s hjoin sign j α l hlabel word hword z hz hready hdem hzdom =>
      hB.cutoff_background_raw_loss (restrictIndex A hSO hSQ hcw hsil hback htS B s) hjoin sign j α l
        (requestedBackgroundLabel_refines hSQ hlabel) word (refines_derivatives hSQ hword) z
        (hact s hz) hready (backgroundDemandAt_refines hSQ (((A.weaken hQO htQ).test s.member).ownerRegion_weaken_subset hSQ) hdem) hzdom
    cutoff_background_loss := fun s hjoin l word hword z hz hready =>
      hB.cutoff_background_loss (restrictIndex A hSO hSQ hcw hsil hback htS B s) hjoin l word
        (refines_derivatives hSQ hword) z (hact s hz) hready
    cutoff_rule_loss := fun s c r hr hd hl cos hc hmech word hword z hz hready =>
      hB.cutoff_rule_loss (restrictIndex A hSO hSQ hcw hsil hback htS B s) c r hr hd hl cos hc hmech word
        (refines_derivatives hSQ hword) z (hact s hz) hready
    cutoff_normalization_loss := fun s hjoin r hr hband word hword z hz hready =>
      hB.cutoff_normalization_loss (restrictIndex A hSO hSQ hcw hsil hback htS B s) hjoin r
        (refines_normalizations hSQ hr) hband word (refines_derivatives hSQ hword) z
        (hact s hz) hready
    cutoff_scale_loss := fun s hjoin sign j l hjl z hz hready hroom =>
      hB.cutoff_scale_loss (restrictIndex A hSO hSQ hcw hsil hback htS B s) hjoin sign j l hjl z
        (hact s hz) hready ((A.test s.member).weaken_domain_mono hSO hQO hback.le hroom)
    join_normalization_loss := fun s j hjoin r hr hband word hword z hz hready hcollar =>
      hB.join_normalization_loss (restrictIndex A hSO hSQ hcw hsil hback htS B s) j hjoin r
        (refines_normalizations hSQ hr) hband word (refines_derivatives hSQ hword) z
        (hact s hz) hready ((A.test s.member).weaken_collar_mono hSO hQO hback.le hcollar)
    later_join_normalization_loss := fun s j hjoin r hr hlt word hword z hz hready hdom =>
      hB.later_join_normalization_loss (restrictIndex A hSO hSQ hcw hsil hback htS B s) j hjoin r
        (refines_normalizations hSQ hr) hlt word (refines_derivatives hSQ hword) z
        (hact s hz) hready ((A.test s.member).weaken_domain_mono hSO hQO hback.le hdom)
    join_factor_loss := fun s j hjoin z hz hready =>
      joinFactorsBoundedAt_refines A hSO hSQ htS hback
        (hB.join_factor_loss (restrictIndex A hSO hSQ hcw hsil hback htS B s) j hjoin z
          (hact s hz) hready)
  }

/-- Restriction of differentiated bounds of a family to a smaller request `S` of `Q`, on the same
family, with the evaluations weakened: every member's bounds are restricted field by field, with the
same constants, threshold, fixed source data, join reserve and cross-clause data. -/
def restrictBounds {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength) (hback : S.backstep = Q.backstep)
    {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E) :
    DifferentiatedPacketBounds (A.weaken hSO htS) (fun i => (E i).weaken hSQ) where
  toUniformPacketBounds := restrictUniform A hSO hSQ hcw hsil hback htS B
  fixedSourceLossData := restrictFixedSourceData A hSO hSQ hcw hsil hback htS B
  sourceLossEvent := by
    intro eta heta
    obtain ⟨K₀, H₀, hfamily, htail⟩ := B.sourceLossEvent eta heta
    refine ⟨K₀, H₀, hfamily, ?_⟩
    intro K H hK hH
    obtain ⟨hK0, hbounds⟩ := htail K H hK hH
    refine ⟨hK0, ?_⟩
    intro hbase
    have hB := hbounds hbase
    exact restrictSourceLossBounds A hSO hSQ hcw hsil hback htS B hB
  background_transition := fun l sign j t ht hm =>
    let old := B.background_transition l sign j t (refines_transitions hSQ t ht) hm
    { truncation := old.truncation
      cutoff_positive := old.cutoff_positive
      truncation_terms := old.truncation_terms
      evaluation := fun i => formulaEvaluation_retarget
        (old.evaluation i) rfl
        (refinedEval_domain (E i) hSQ hback) (refinedEval_lift (E i) hSQ)
        (fun _ hz => ⟨(A.test i).weaken_fringe_mono hSO hQO hback.le hz.1, inWindow_refines hSQ le_rfl rfl hz.2⟩)
      estimate := fun i word hword z hz =>
        old.estimate i word (refines_derivatives hSQ hword) z
          ⟨(A.test i).weaken_fringe_mono hSO hQO hback.le hz.1, inWindow_refines hSQ le_rfl rfl hz.2⟩
      zero_child := fun i h word hword z hz =>
        old.zero_child i h word (refines_derivatives hSQ hword) z
          ⟨(A.test i).weaken_fringe_mono hSO hQO hback.le hz.1, inWindow_refines hSQ le_rfl rfl hz.2⟩ }
  background_label_transition := fun l sign j α t ht hα hreq =>
    let old := B.background_label_transition l sign j α t (refines_transitions hSQ t ht) hα
      (requestedBackgroundTransition_refines hSQ hreq)
    { truncation := old.truncation
      truncation_terms := old.truncation_terms
      evaluation := fun i => formulaEvaluation_retarget
        (old.evaluation i) rfl
        (refinedEval_domain (E i) hSQ hback) (refinedEval_lift (E i) hSQ)
        (fun _ hz => ⟨(A.test i).weaken_fringe_mono hSO hQO hback.le hz.1, inWindow_refines hSQ le_rfl rfl hz.2⟩)
      estimate := fun i word hword z hz =>
        old.estimate i word (refines_derivatives hSQ hword) z
          ⟨(A.test i).weaken_fringe_mono hSO hQO hback.le hz.1, inWindow_refines hSQ le_rfl rfl hz.2⟩ }
  differentiated_background_join := fun i sign j h l word hword z hz hready =>
    B.differentiated_background_join i sign j h l word (refines_derivatives hSQ hword) z (by first | (rw [weaken_family_room_eq A hQO hSO hSQ htQ htS hback _] at hz; exact hz) | exact hz) hready

/-- The actual numerical source losses restrict to the same cut, including
cutoff and normalization jets and the original source costs.
Source: 03-separation.tex:91–112,174–205; 04-calculus.tex:407–429. -/
theorem restrictBounds_sourceLossBounds {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength) (hback : S.backstep = Q.backstep)
    {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E)
    {eta K : ℝ} {H : RateThreshold m}
    (loss : NumericalSourceLossBounds (A.weaken hQO htQ) E B.toUniformPacketBounds
      B.fixedSourceLossData eta K H) :
    let bound := restrictBounds A hSO hSQ hcw hsil hback htS B
    NumericalSourceLossBounds (A.weaken hSO htS) (fun i => (E i).weaken hSQ)
      bound.toUniformPacketBounds bound.fixedSourceLossData eta K H :=
  restrictSourceLossBounds A hSO hSQ hcw hsil hback htS B loss

#print axioms restrictBounds_sourceLossBounds

section SourceIdentities

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O}
    (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength) (hback : S.backstep = Q.backstep)
    {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder)
    {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E)

@[simp] theorem restrictIndex_member
    (src : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS B)) :
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).member = src.member := rfl

@[simp] theorem restrictIndex_sign
    (src : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS B)) :
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).sign = src.sign := rfl

@[simp] theorem restrictIndex_band
    (src : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS B)) :
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).band = src.band := rfl

@[simp] theorem restrictIndex_mechanism
    (src : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS B)) :
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).term.mechanism = src.term.mechanism := rfl

@[simp] theorem restrictIndex_value
    (src : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS B)) :
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).term.value = src.term.value := rfl

@[simp] theorem restrictIndex_cost
    (src : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS B)) :
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).term.cost = src.term.cost := rfl

@[simp] theorem restrictIndex_costLower
    (src : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS B)) :
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).term.costLower = src.term.costLower := rfl

@[simp] theorem restrictIndex_precision
    (src : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS B)) :
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).term.precision = src.term.precision := rfl

@[simp] theorem restrictIndex_prefactor
    (src : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS B)) :
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).term.prefactor = src.term.prefactor := rfl

@[simp] theorem restrictBounds_threshold :
    (restrictBounds A hSO hSQ hcw hsil hback htS B).threshold = B.threshold := rfl

@[simp] theorem restrictBounds_constant :
    (restrictBounds A hSO hSQ hcw hsil hback htS B).constant = B.constant := rfl

@[simp] theorem restrictBounds_joinWeight :
    (restrictBounds A hSO hSQ hcw hsil hback htS B).joinWeight = B.joinWeight := rfl

@[simp] theorem restrictBounds_joinReserve :
    (restrictBounds A hSO hSQ hcw hsil hback htS B).joinReserve = B.joinReserve := rfl

end SourceIdentities

end Hilbert16.Blueprint.RequestBoundsRestriction
