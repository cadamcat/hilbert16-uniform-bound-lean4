import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
/-! # The identity transports differentiated bounds to an overlay demand -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

private theorem RequestedSourceObject.mono {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R O : PacketRequest m n k b} (h : R.Refines O)
    {sign : Bool} {j : Fin m} {a : PacketAtom C}
    (ha : RequestedSourceObject R sign j a) : RequestedSourceObject O sign j a := by
  rcases ha with ⟨α, rfl, hlabel⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hbackground⟩
  · rcases hlabel with hlabel | ⟨v, hv, hrest⟩
    · exact Or.inl ⟨α, rfl, Or.inl (h.1 hlabel)⟩
    · exact Or.inl ⟨α, rfl, Or.inr ⟨v, h.2.2.2.1 v hv, hrest⟩⟩
  · exact Or.inr (Or.inl ⟨l, rfl⟩)
  · rcases h with ⟨_, _, _, huses, _, _, _, _, _, _, _, _, _⟩
    rcases hbackground with ⟨u, hu, hsign, hnode, hlabel⟩
    exact Or.inr (Or.inr ⟨l, α, rfl, ⟨u, huses u hu, hsign, hnode, hlabel⟩⟩)

private theorem RequestedBackgroundLabel.monoLocal {m n k : ℕ} {b : Space n}
    {R O : PacketRequest m n k b} (h : R.Refines O)
    {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
    (hreq : RequestedBackgroundLabel R sign j α l) :
    RequestedBackgroundLabel O sign j α l := by
  rcases h with ⟨_, _, _, huses, _, _, _, _, _, _, _, _, _⟩
  rcases hreq with ⟨u, hu, hsign, hnode, hlabel⟩
  exact ⟨u, huses u hu, hsign, hnode, hlabel⟩

/-- Forgetting requests preserves the matching transition and its owned occurrence.
See 03-separation.tex:115–147 and 04-calculus.tex:141–158. -/
private theorem RequestedBackgroundTransition.monoLocal {m n k : ℕ} {b : Space n}
    {R O : PacketRequest m n k b} (h : R.Refines O) {l : Fin m} {sign : Bool} {j : Fin m}
    {α : Space j.val} {t : TransitionRequest m}
    (hreq : RequestedBackgroundTransition R l sign j α t) :
    RequestedBackgroundTransition O l sign j α t := by
  obtain ⟨hm, v, hv, hrest⟩ := hreq
  exact ⟨hm, v, h.2.2.2.1 v hv, hrest⟩

section WeakenDemands

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}

/-- A main demand of the weaker request is one of the original request on the same rooms.
Source: 03-separation.tex:91–147 and 04-calculus.tex:34–39,95–109. -/
private theorem mainDemandAt_weakenLocal {T : PacketTest F n b O} (h : R.Refines O)
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (hd : (T.weaken h).MainDemandAt R sign α z) :
    T.MainDemandAt O sign α z := by
  rcases hd with ⟨j, p, hα, hl, hz⟩ | ⟨v, hv, hrest⟩
  · exact Or.inl ⟨j, p, hα, h.1 hl, T.ownerRegion_weaken_subset h _ _ _ hz⟩
  · obtain ⟨hb,hs,hl,ho,hz⟩ := hrest
    exact Or.inr ⟨v, h.2.2.2.1 v hv, hb, hs, hl, ho, T.ownerRegion_weaken_subset h _ _ _ hz⟩

/-- A factor tested for source losses in the smaller demand was already present in the
larger one.
See 03-separation.tex:91–147,174–205 and 04-calculus.tex:407–429. -/
private theorem mainLossDemandAt_weakenLocal {T : PacketTest F n b O} (h : R.Refines O)
    {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : (T.weaken h).MainLossDemandAt R sign α z) : T.MainLossDemandAt O sign α z := by
  rcases hd with hd | ⟨ht, hl⟩
  · exact Or.inl (mainDemandAt_weakenLocal h hd)
  · exact Or.inr ⟨ht, h.1 hl⟩

/-- An owned background use remains at its original point in the larger demand.
See 03-separation.tex:115–147 and 04-calculus.tex:141–158. -/
private theorem backgroundDemandAt_weakenLocal {T : PacketTest F n b O} (h : R.Refines O)
    {l : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hd : (T.weaken h).BackgroundDemandAt R l sign α z) : T.BackgroundDemandAt O l sign α z := by
  obtain ⟨v, hv, hs, hb, hl, ho, hz⟩ := hd
  exact ⟨v, h.2.2.2.1 v hv, hs, hb, hl, ho, T.ownerRegion_weaken_subset h _ _ _ hz⟩

/-- The weaker request has the smaller backstep, so its window lies in the original one.
See 03-separation.tex:91–147 and 04-calculus.tex:46–53,66–77. -/
private theorem inWindow_weakenLocal {T : PacketTest F n b O} (h : R.Refines O)
    {H : RateThreshold m} {u : ℝ} (hw : (T.weaken h).InWindow H u) : T.InWindow H u :=
  ⟨(sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 T.workingAnchor).trans hw.1, hw.2⟩

/-- The shorter interval lies in the original one with the same angular regions.
See 03-separation.tex:91–147 and 04-calculus.tex:46–53,66–77. -/
private theorem admittedRegion_weakenLocal {T : PacketTest F n b O} (h : R.Refines O)
    {H : RateThreshold m} {sign : Bool} {j : Fin m} {r : PacketRegion} :
    (T.weaken h).admittedRegion H sign j r ⊆ T.admittedRegion H sign j r :=
  fun _ hz => ⟨T.ownerRegion_weaken_subset h _ _ _ hz.1, inWindow_weakenLocal h hz.2⟩

/-- Every source occurrence on the restricted interval is present in the original region.
See 03-separation.tex:91–147,174–205 and 04-calculus.tex:407–429. -/
private theorem sourceRegion_weakenLocal {T : PacketTest F n b O} (h : R.Refines O)
    {H : RateThreshold m} {sign : Bool} {j : Fin m} {a : PacketAtom C} :
    (T.weaken h).sourceRegion H sign j a ⊆ T.sourceRegion H sign j a := by
  intro z hz
  refine ⟨admittedRegion_weakenLocal h hz.1, ?_⟩
  have hd := hz.2
  cases a with
  | raw sign α => exact mainDemandAt_weakenLocal h hd
  | backgroundRaw l sign α => exact backgroundDemandAt_weakenLocal h hd
  | background => trivial
  | logarithm => trivial
  | cutoff => trivial

/-- Coverage of the larger demand supplies every retained occurrence at that point.
See 03-separation.tex:91–147 and 04-calculus.tex:46–53,66–77. -/
private theorem coverAt_weakenLocal {T : PacketTest F n b O} (h : R.Refines O)
    {domain : Bool → PacketLabel m → Set ℂ} {background : Fin m → Bool → PacketLabel m → Set ℂ}
    {z : ℂ} (hc : T.CoverAt domain background z) : (T.weaken h).CoverAt domain background z :=
  ⟨fun sign α hd => hc.1 sign α (mainDemandAt_weakenLocal h hd),
    fun v hv l hl ho hz => hc.2 v (h.2.2.2.1 v hv) l hl ho (T.ownerRegion_weaken_subset h _ _ _ hz)⟩

end WeakenDemands

private def FormulaEvaluation.retarget {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}
    {T : PacketTest F n b O} {U : PacketTest F n b R}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    {f : PacketFormula C} {D : Set ℂ} (FE : FormulaEvaluation E f D)
    (hinput : U.input = T.input)
    (hdomain : ∀ (a : PacketAtom C), a.domain E' = a.domain E)
    (hlift : ∀ (a : PacketAtom C), (a.evaluation E').lift = (a.evaluation E).lift) :
    FormulaEvaluation E' f D where
  atom_domains := fun a ha => by
    rw [hdomain a]
    exact FE.atom_domains a ha
  jet := FE.jet
  local_formula := fun z hz => by
    obtain ⟨W, v, hW, hzW, hreps, hregular, hjet⟩ := FE.local_formula z hz
    refine ⟨W, v, hW, ?_, ?_, hregular, ?_⟩
    · simpa [hinput] using hzW
    · intro a ha
      obtain ⟨r, htag, hsubset, heq⟩ := hreps a ha
      exact ⟨r, htag.trans (hlift a).symm, hsubset, heq⟩
    · intro word
      simpa [hinput] using hjet word

private def FormulaEvaluation.restrictTo {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {f : PacketFormula C} {D D' : Set ℂ}
    (FE : FormulaEvaluation E f D) (hD : D' ⊆ D) : FormulaEvaluation E f D' where
  atom_domains := fun a ha => hD.trans (FE.atom_domains a ha)
  jet := FE.jet
  local_formula := fun z hz => FE.local_formula z (hD hz)

/-
Proof sketch. Fix differentiated bounds `B` on the base request `O`, and a
demand `R` with `R.Refines O`. The overlay `R.overlay O` keeps `R`'s labels,
uses, transitions and derivative words, and `O`'s normalizations and numerical
controls. Weaken the base family to that overlay and keep the identity
evaluation. Copy the uniform bounds, restricting labels and words along the
refinement, and retarget formula evaluations. Send each source index of the
weakened bounds to the base index with the same member, sign, band, atom,
word, direction and source number.

The fixed source data are those same normalizations, the same join weight and
reserve, and the same source lists, chosen before any loss level. For each
positive level, reuse the base event's witnesses and every later constant and
threshold: each of the ten numerical source bounds restricts along that index,
keeping readiness and the cost lower bound. The output uses these bounds with
coefficients `1` and `0` at every level, both for cutoff factors together with
the current scale and for later-join factors.
-/
/-- The identity forward evaluation carries full differentiated bounds from a
base family to the same family with the overlay demand, at no side-weight
cost. Source: 03-separation.tex:93–112; 04-calculus.tex:101–158. -/
theorem PreparedBoundsTransport.identity {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) :
    PreparedBoundsTransport (C := C) (Q := C) id PacketRequest.refines_refl
      (identityOverlayEvaluate C) (fun _ _ => 0) := by
  intro ι R O hPO A_base E_base K B _hGrowth hside
  let hWO := PacketRequest.overlay_refines_right
    ((PacketRequest.refines_refl R).trans hPO)
  have hWO' := hWO
  rcases hWO' with ⟨_hlabels, _hjoins, hderivatives, huses, _hside, _hepsilon,
    htransitions, hnormalizations, _hjet, _htaylor, _hbackstep, _hsmaller, _hlarger, _⟩
  let A' := A_base.weaken hWO rfl
  let E' : ∀ i, PacketEvaluation C (A'.test i) := fun i =>
    preparedOverlayEvaluation id PacketRequest.refines_refl (identityOverlayEvaluate C) hPO (E_base i)
  have hinput (i : ι) : (A'.test i).input = (A_base.test i).input :=
    PacketTest.weaken_input (A_base.test i) hWO
  have hRoomEq (i : ι) (sign : Bool) (j : Fin m) :
      (A'.test i).geometry.room sign j = (A_base.test i).geometry.room sign j :=
    (A_base.test i).weaken_room_of_backstep hWO rfl sign j
  have hmem (i : ι) {sign : Bool} {j : Fin m} {z : ℂ} {X : BandRoom sign → Set ℂ}
      (hz : z ∈ X ((A'.test i).geometry.room sign j)) :
      z ∈ X ((A_base.test i).geometry.room sign j) := hRoomEq i sign j ▸ hz
  have hloss (i : ι) (sign : Bool) (α : PacketLabel m) {z : ℂ}
      (hz : z ∈ (E' i).lossDomain sign α) : z ∈ (E_base i).lossDomain sign α := by
    unfold PacketEvaluation.lossDomain at hz ⊢
    split_ifs at hz ⊢ with h
    · exact ⟨hmem i (X := BandRoom.belowSide) hz.1, hz.2⟩
    · exact hz
  have hdomain (i : ι) (a : PacketAtom C) : a.domain (E' i) = a.domain (E_base i) := by
    cases a with
    | raw => rfl
    | backgroundRaw => rfl
    | background sign j l => exact congrArg BandRoom.domain (hRoomEq i sign j)
    | logarithm sign j l => exact congrArg BandRoom.domain (hRoomEq i sign j)
    | cutoff => rfl
  have hlift (i : ι) (a : PacketAtom C) :
      (a.evaluation (E' i)).lift = (a.evaluation (E_base i)).lift := by
    cases a <;> rfl
  have hjet (i : ι) (a : PacketAtom C) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
      (a.evaluation (E' i)).jet word z = (a.evaluation (E_base i)).jet word z := by
    cases a <;> rfl
  have hregion (i : ι) (sign : Bool) (j : Fin m) (s : SourceMechanism C j) :
      s.region (E' i) sign = s.region (E_base i) sign := by
    cases s with
    | cutoff c node earlier dependent child_later cosineNode later =>
      apply Set.ext
      intro z
      simp only [SourceMechanism.region, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hz, slot, hslot⟩
        have hz' : z ∈ (E_base i).cutoffDomain c :=
          (congrArg (fun D : Set ℂ => z ∈ D) (hdomain i (.cutoff c))).mp hz
        refine ⟨hz', slot, ?_⟩
        have hj := hjet i (.cutoff c) [slot] z
        change ((E' i).cutoff c).jet [slot] z = ((E_base i).cutoff c).jet [slot] z at hj
        rw [hj] at hslot
        exact hslot
      · rintro ⟨hz, slot, hslot⟩
        have hz' : z ∈ (E' i).cutoffDomain c :=
          (congrArg (fun D : Set ℂ => z ∈ D) (hdomain i (.cutoff c))).mpr hz
        refine ⟨hz', slot, ?_⟩
        have hj := hjet i (.cutoff c) [slot] z
        change ((E' i).cutoff c).jet [slot] z = ((E_base i).cutoff c).jet [slot] z at hj
        rw [hj]
        exact hslot
    | join node earlier => exact congrArg BandRoom.collar (hRoomEq i sign node)
  have hcol : ∀ i u, SafeColumn (E_base i) B.threshold B.constant u →
      SafeColumn (E' i) B.threshold B.constant u := by
    intro i u c
    refine {
      growth := ?_
      entering := ?_
      background_growth := ?_
      background_entering := ?_
    }
    · intro sign j α word hword z hz hre hwin hdem
      exact c.growth sign j α word (hderivatives hword) z (hmem i hz) hre
        (inWindow_weakenLocal (T := A_base.test i) hWO hwin)
        (mainDemandAt_weakenLocal (T := A_base.test i) hWO hdem)
    · intro sign j hpos α hexception word hword z hz₁ hz₂ hwin hdem hwindow
      exact c.entering sign j hpos α hexception word
        (hderivatives hword) z (hmem i hz₁) (hmem i hz₂) (inWindow_weakenLocal (T := A_base.test i) hWO hwin)
        (mainDemandAt_weakenLocal (T := A_base.test i) hWO hdem) hwindow
    · intro sign j α l hlabel word hword z hz hre hwin hdem
      exact c.background_growth sign j α l (RequestedBackgroundLabel.monoLocal hWO hlabel)
        word (hderivatives hword) z (hmem i hz) hre (inWindow_weakenLocal (T := A_base.test i) hWO hwin)
        (backgroundDemandAt_weakenLocal (T := A_base.test i) hWO hdem)
    · intro sign j hpos α l hlabel hexception word hword z hz₁ hz₂ hwin hdem hwindow
      exact c.background_entering sign j hpos α l
        (RequestedBackgroundLabel.monoLocal hWO hlabel) hexception word (hderivatives hword) z (hmem i hz₁) (hmem i hz₂) (inWindow_weakenLocal (T := A_base.test i) hWO hwin)
        (backgroundDemandAt_weakenLocal (T := A_base.test i) hWO hdem) hwindow
  let U : UniformPacketBounds A' E' := {
    constant := B.constant
    constant_positive := B.constant_positive
    threshold := B.threshold
    threshold_expressions := B.threshold_expressions
    coverage := fun i z hwin =>
      coverAt_weakenLocal hWO (B.coverage i z (inWindow_weakenLocal (T := A_base.test i) hWO hwin))
    comparisons_diverge := B.comparisons_diverge
    raw_growth := fun i sign j α word hword z hz =>
      B.raw_growth i sign j α word (hderivatives hword) z
        ⟨admittedRegion_weakenLocal (T := A_base.test i) hWO hz.1,
          mainDemandAt_weakenLocal (T := A_base.test i) hWO hz.2⟩
    side_growth := fun i sign j α word hword z hz hdem =>
      B.side_growth i sign j α word (hderivatives hword) z
        (admittedRegion_weakenLocal (T := A_base.test i) hWO hz)
        (mainDemandAt_weakenLocal (T := A_base.test i) hWO hdem)
    background_raw_growth := fun i sign j α l hlabel word hword z hz hwin hdem =>
      B.background_raw_growth i sign j α l (RequestedBackgroundLabel.monoLocal hWO hlabel)
        word (hderivatives hword) z (hmem i hz) (inWindow_weakenLocal (T := A_base.test i) hWO hwin)
        (backgroundDemandAt_weakenLocal (T := A_base.test i) hWO hdem)
    background_raw_side := fun i sign j α l hlabel word hword z hz hwin hdem =>
      B.background_raw_side i sign j α l (RequestedBackgroundLabel.monoLocal hWO hlabel)
        word (hderivatives hword) z (hmem i hz) (inWindow_weakenLocal (T := A_base.test i) hWO hwin)
        (backgroundDemandAt_weakenLocal (T := A_base.test i) hWO hdem)
    background_jets := by
      obtain ⟨K, hK⟩ := B.background_jets
      exact ⟨K, fun i sign j l word hword z hz hready =>
        hK i sign j l word (hderivatives hword) z (hmem i hz) hready⟩
    safe_columns := by
      intro i a ha hready
      obtain ⟨u, hu, c⟩ := B.safe_columns i a
        ((A_base.test i).weaken_commonStart_of_backstep hWO rfl ▸ ha) hready
      exact ⟨u, hu, hcol i u c⟩
    transition := fun t ht => by
      let old := B.transition t (htransitions t ht)
      exact {
        truncation := old.truncation
        truncation_terms := old.truncation_terms
        evaluation := fun i =>
          ((old.evaluation i).restrict (admittedRegion_weakenLocal (T := A_base.test i) hWO)).retarget
            (hinput i) (hdomain i) (hlift i)
        estimate := fun i word hword z hz =>
          old.estimate i word (hderivatives hword) z
            (admittedRegion_weakenLocal (T := A_base.test i) hWO hz)
      }
    joinPrecision := B.joinPrecision
    joinPrecision_positive := B.joinPrecision_positive
    fringePrecision := B.fringePrecision
    fringePrecision_positive := B.fringePrecision_positive
    background_join := fun i sign j h l z hz hready =>
      B.background_join i sign j h l z (hmem i hz) hready
    background_fringe := fun i sign j h l z hz hready =>
      B.background_fringe i sign j h l z (hmem i hz) hready
    sourceCount := B.sourceCount
    sourcePrecision := B.sourcePrecision
    sourcePrecision_positive := B.sourcePrecision_positive
    sources := fun i sign j a ha word hword direction => by
      let old := B.sources i sign j a (RequestedSourceObject.mono hWO ha) word
        (hderivatives hword) direction
      refine {
        count := old.count
        source := fun q => by
          let s := old.source q
          refine {
            mechanism := s.mechanism
            value := s.value
            support := by
              rw [hregion i sign j s.mechanism]
              exact s.support
            cost := s.cost
            costLower := s.costLower
            costLower_positive := s.costLower_positive
            cost_comparison := fun z hz => s.cost_comparison z (hmem i hz)
            cost_positive := fun z hz => s.cost_positive z (hmem i hz)
            prefactor := s.prefactor
            prefactor_positive := s.prefactor_positive
            precision := s.precision
            precision_positive := s.precision_positive
            estimate := fun z hz => s.estimate z (hmem i hz)
          }
        atom_domain := by
          intro z hz
          rw [hdomain i a]
          exact old.atom_domain (sourceRegion_weakenLocal (T := A_base.test i) hWO hz)
        exact_sum := by
          intro z hz
          have hdefect :
              liftedDefect (a.evaluation (E' i)) word direction z =
                liftedDefect (a.evaluation (E_base i)) word direction z := by
            cases direction with
            | independent j0 =>
              simp only [liftedDefect]
              rw [hjet i a ((j0, true) :: word) z, hjet i a ((j0, false) :: word) z]
            | path =>
              simp only [liftedDefect]
              have hfun : (a.evaluation (E' i)).jet word = (a.evaluation (E_base i)).jet word :=
                funext (hjet i a word)
              rw [hfun]
          calc
            liftedDefect (a.evaluation (E' i)) word direction z =
                liftedDefect (a.evaluation (E_base i)) word direction z := hdefect
            _ = ∑ q, (old.source q).value z :=
              old.exact_sum z (sourceRegion_weakenLocal (T := A_base.test i) hWO hz)
        root_count := old.root_count
      }
    source_count := fun i sign j a ha word hword direction =>
      B.source_count i sign j a (RequestedSourceObject.mono hWO ha) word
        (hderivatives hword) direction
    source_precision := fun i sign j a ha word hword direction q =>
      B.source_precision i sign j a (RequestedSourceObject.mono hWO ha) word
        (hderivatives hword) direction q
    source_prefactor := fun i sign j a ha word hword direction q =>
      B.source_prefactor i sign j a (RequestedSourceObject.mono hWO ha) word
        (hderivatives hword) direction q
    source_cost_lower := fun i sign j a ha word hword direction q =>
      B.source_cost_lower i sign j a (RequestedSourceObject.mono hWO ha) word
        (hderivatives hword) direction q
  }
  let toBase (s : PacketSourceIndex U) : PacketSourceIndex B.toUniformPacketBounds := {
    member := s.member
    sign := s.sign
    band := s.band
    atom := s.atom
    requested := RequestedSourceObject.mono hWO s.requested
    word := s.word
    word_requested := hderivatives s.word_requested
    direction := s.direction
    index := s.index
  }
  have active_sub (s : PacketSourceIndex U) : s.active ⊆ (toBase s).active :=
    fun _ hz => ⟨sourceRegion_weakenLocal (T := A_base.test s.member) hWO hz.1, hz.2⟩
  let Dsrc : FixedSourceLossData A' E' U := {
    normalization := fun i sign r hr =>
      ((B.normalization i sign r hr).retarget (hinput i) (hdomain i) (hlift i)).restrictTo
        (fun _ hz => hmem i hz)
    joinWeight := B.joinWeight
    joinWeight_nonnegative := B.joinWeight_nonnegative
    joinReserve := B.joinReserve
    joinReserve_positive := B.joinReserve_positive
    joinReserve_lt_one := B.joinReserve_lt_one
    join_precision_room := by
      intro s j hjoin
      have hjoin' : (toBase s).term.mechanism.joinIndex = some j := by
        simpa [toBase, PacketSourceIndex.term, U] using hjoin
      exact B.join_precision_room (toBase s) j hjoin'
  }
  let D : DifferentiatedPacketBounds A' E' := {
    toUniformPacketBounds := U
    fixedSourceLossData := Dsrc
    sourceLossEvent := by
      intro epsilon hε
      rcases B.sourceLossEvent epsilon hε with ⟨K₀, H₀, hallowed, hlater⟩
      refine ⟨K₀, H₀, hallowed, ?_⟩
      intro K H hK₀ hH₀
      rcases hlater K H hK₀ hH₀ with ⟨hKnn, hrest⟩
      refine ⟨hKnn, ?_⟩
      intro hcmp
      have hNum := hrest hcmp
      exact {
        cost_large := fun s z hz hready =>
          hNum.cost_large (toBase s) z (active_sub s hz) hready
        cutoff_raw_loss := fun s hjoin sign α word hword z hz hready hdem hdom => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = none := by
            simpa [toBase, PacketSourceIndex.term, U] using hjoin
          exact hNum.cutoff_raw_loss (toBase s) hjoin' sign α word
            (hderivatives hword) z (active_sub s hz) hready
            (mainLossDemandAt_weakenLocal (T := A_base.test s.member) hWO hdem) (hloss s.member sign α hdom)
        cutoff_background_raw_loss :=
          fun s hjoin sign j α l hlabel word hword z hz hready hdem hdom => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = none := by
            simpa [toBase, PacketSourceIndex.term, U] using hjoin
          exact hNum.cutoff_background_raw_loss (toBase s) hjoin' sign j α l
            (RequestedBackgroundLabel.monoLocal hWO hlabel) word (hderivatives hword) z
            (active_sub s hz) hready
            (backgroundDemandAt_weakenLocal (T := A_base.test s.member) hWO hdem) hdom
        cutoff_background_loss := fun s hjoin l word hword z hz hready => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = none := by
            simpa [toBase, PacketSourceIndex.term, U] using hjoin
          exact hNum.cutoff_background_loss (toBase s) hjoin' l word (hderivatives hword) z
            (active_sub s hz) hready
        cutoff_rule_loss := fun s c r hr hd hl cos hc hmech word hword z hz hready => by
          have hmech' : (toBase s).term.mechanism =
              SourceMechanism.cutoff c r hr hd hl cos hc := by
            simpa [toBase, PacketSourceIndex.term, U] using hmech
          exact hNum.cutoff_rule_loss (toBase s) c r hr hd hl cos hc hmech' word
            (hderivatives hword) z (active_sub s hz) hready
        cutoff_normalization_loss := fun s hjoin r hr hband word hword z hz hready => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = none := by
            simpa [toBase, PacketSourceIndex.term, U] using hjoin
          exact hNum.cutoff_normalization_loss (toBase s) hjoin' r hr hband word
            (hderivatives hword) z (active_sub s hz) hready
        cutoff_scale_loss := fun s hjoin sign j l hjl z hz hready hroom => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = none := by
            simpa [toBase, PacketSourceIndex.term, U] using hjoin
          exact hNum.cutoff_scale_loss (toBase s) hjoin' sign j l hjl z
            (active_sub s hz) hready (hmem s.member hroom)
        join_normalization_loss := fun s j hjoin r hr hband word hword z hz hready hcollar => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = some j := by
            simpa [toBase, PacketSourceIndex.term, U] using hjoin
          exact hNum.join_normalization_loss (toBase s) j hjoin' r hr hband word
            (hderivatives hword) z (active_sub s hz) hready (hmem s.member hcollar)
        later_join_normalization_loss := fun s j hjoin r hr hlt word hword z hz hready hdom => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = some j := by
            simpa [toBase, PacketSourceIndex.term, U] using hjoin
          exact hNum.later_join_normalization_loss (toBase s) j hjoin' r hr hlt word
            (hderivatives hword) z (active_sub s hz) hready (hmem s.member hdom)
        join_factor_loss := fun s j hjoin z hz hready => by
          have hjoin' : (toBase s).term.mechanism.joinIndex = some j := by
            simpa [toBase, PacketSourceIndex.term, U] using hjoin
          have h := hNum.join_factor_loss (toBase s) j hjoin' z
            (active_sub s hz) hready
          unfold JoinFactorsBoundedAt at h ⊢
          exact ⟨fun sign l α hjl hdem word hw hzr hd =>
              h.1 sign l α hjl (mainDemandAt_weakenLocal (T := A_base.test s.member) hWO hdem) word (hderivatives hw) (hmem s.member hzr) hd,
            fun sign l α l' hjl hl word hw hzr hdem hd =>
              h.2.1 sign l α l' hjl (RequestedBackgroundLabel.monoLocal hWO hl) word
                (hderivatives hw) (hmem s.member hzr)
                (backgroundDemandAt_weakenLocal (T := A_base.test s.member) hWO hdem) hd,
            fun sign l l' hjl word hw hzr => h.2.2.1 sign l l' hjl word
              (hderivatives hw) (hmem s.member hzr),
            fun sign l l' hjl hll hzr => h.2.2.2 sign l l' hjl hll (hmem s.member hzr)⟩
      }
    background_transition := fun l sign j t ht hm => by
      let old := B.background_transition l sign j t (htransitions t ht) hm
      exact {
        truncation := old.truncation
        cutoff_positive := old.cutoff_positive
        truncation_terms := old.truncation_terms
        evaluation := fun i =>
          ((old.evaluation i).restrict (admittedRegion_weakenLocal (T := A_base.test i) hWO)).retarget
            (hinput i) (hdomain i) (hlift i)
        estimate := fun i word hword z hz =>
          old.estimate i word (hderivatives hword) z
            (admittedRegion_weakenLocal (T := A_base.test i) hWO hz)
        zero_child := fun i h word hword z hz =>
          old.zero_child i h word (hderivatives hword) z
            (admittedRegion_weakenLocal (T := A_base.test i) hWO hz)
      }
    background_label_transition := fun l sign j α t ht hα hreq => by
      let old := B.background_label_transition l sign j α t (htransitions t ht) hα
        (RequestedBackgroundTransition.monoLocal hWO hreq)
      exact {
        truncation := old.truncation
        truncation_terms := old.truncation_terms
        evaluation := fun i =>
          ((old.evaluation i).restrict (admittedRegion_weakenLocal (T := A_base.test i) hWO)).retarget
            (hinput i) (hdomain i) (hlift i)
        estimate := fun i word hword z hz =>
          old.estimate i word (hderivatives hword) z
            (admittedRegion_weakenLocal (T := A_base.test i) hWO hz)
      }
    differentiated_background_join := fun i sign j h l word hword z hz hready =>
      B.differentiated_background_join i sign j h l word (hderivatives hword) z (hmem i hz) hready
  }
  refine ⟨D, ⟨hcol, ?_, ?_, ⟨1, 0, zero_le_one, le_rfl, ?_, ?_⟩⟩⟩
  · intro s hjoin
    have hjoin' : (toBase s).term.mechanism.joinIndex = none := by
      simpa [toBase, PacketSourceIndex.term, U] using hjoin
    exact ⟨toBase s, hjoin', rfl, rfl, rfl, active_sub s, fun _ _ => rfl⟩
  · intro s j hjoin
    have hjoin' : (toBase s).term.mechanism.joinIndex = some j := by
      simpa [toBase, PacketSourceIndex.term, U] using hjoin
    exact ⟨toBase s, hjoin', rfl, rfl, rfl, active_sub s, le_rfl⟩
  · intro eta c _hη _hc i sign j z cost _hroom h
    simp only [one_mul, add_zero] at h ⊢
    unfold DifferentiatedPacketBounds.LossControlledAt at h ⊢
    unfold SourceControlledPacketBounds.LossControlledAt NumericalLossFactorsAt at h ⊢
    rcases h with ⟨⟨hraw, hbgraw, hbg, hnorm⟩, hscale⟩
    exact ⟨⟨fun sign' α hα word hw hd =>
        hraw sign' α (mainLossDemandAt_weakenLocal (T := A_base.test i) hWO hα) word
          (hderivatives hw) (hloss i sign' α hd),
      fun sign' j' α l hl word hw hdem hd =>
        hbgraw sign' j' α l (RequestedBackgroundLabel.monoLocal hWO hl) word
          (hderivatives hw) (backgroundDemandAt_weakenLocal (T := A_base.test i) hWO hdem) hd,
      fun l word hw => hbg l word (hderivatives hw),
      fun r hr hb word hw => hnorm r hr hb word (hderivatives hw)⟩,
      fun sign' j' l hjl hd => hscale sign' j' l hjl (hmem i hd)⟩
  · intro eta c _hη _hc i j z h
    simp only [one_mul, add_zero] at h ⊢
    unfold JoinFactorsBoundedAt at h ⊢
    exact ⟨fun sign l α hjl hdem word hw hzr hd =>
        h.1 sign l α hjl (mainDemandAt_weakenLocal (T := A_base.test i) hWO hdem) word
          (hderivatives hw) (hmem i hzr) hd,
      fun sign l α l' hjl hl word hw hzr hdem hd =>
        h.2.1 sign l α l' hjl (RequestedBackgroundLabel.monoLocal hWO hl) word
          (hderivatives hw) (hmem i hzr) (backgroundDemandAt_weakenLocal (T := A_base.test i) hWO hdem) hd,
      fun sign l l' hjl word hw hzr => h.2.2.1 sign l l' hjl word
        (hderivatives hw) (hmem i hzr),
      fun sign l l' hjl hll hzr => h.2.2.2 sign l l' hjl hll (hmem i hzr)⟩

end Hilbert16.Blueprint
