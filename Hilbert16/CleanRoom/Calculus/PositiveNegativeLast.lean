import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeiling
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCleanedGaps
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAsked
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJoin
import Hilbert16.CleanRoom.Calculus.PositiveNegativeNormal
import Hilbert16.CleanRoom.Calculus.PositiveNegativeReduction
import Hilbert16.CleanRoom.Calculus.PositiveNegativeSubseq
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalNegativeJet
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The deleted children at the last band

At the last band the deleted children of the zero prefix are terminal: their raws are their coefficients, which are zero
germs in a positive packet, so on a working request whose larger room lies in the coefficient domains of the finitely
many negative terminal children of the zero prefixes, every jet of every deleted child vanishes at the points where the
response covers its demands (`CoreConfiguration.exists_level_last`). So the decay of the deleted children is needed only
at the bands before the last (`ChildDecaySubsequencesBelowLast`): along a sequence of points, either infinitely many lie
at bands before the last, and a subsequence of them is read by the decay, or eventually all lie at the last band, where
the deleted children vanish (`negativeSequencesWith_of_belowLast`). The room of the replies lies in those coefficient
domains (`negativeCoreAsked_of_belowLast`). With one band nothing is left (`negativeDecayBelowLast_of_one`).
Source: `04-calculus.tex:95–109,494–537,569–586`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b}

/-- The exponent of the terminal child of the zero prefix of the last band is the zero vector followed by the child. -/
theorem terminalExponent_child_last {d : ℕ} (π : Space (Fin.last d).val) (hπ : π = 0) (a : ℝ)
    (h : (PacketLabel.child (Fin.last d) π a).1 = Fin.last (d + 1)) :
    (PacketLabel.child (Fin.last d) π a).terminalExponent h = Fin.snoc (0 : Space d) a := by
  subst hπ
  rfl

/-- For each configuration there is a level from which, at its points ready at that level at the last band, the deleted
children vanish, when the larger room of its working request lies in the coefficient domains of the negative terminal
children of the zero prefixes: the response covers the child domains of the plan there, and in a positive packet the
coefficient of a negative terminal child is a zero germ. Source: `04-calculus.tex:95–109,494–537,569–586`. -/
theorem CoreConfiguration.exists_level_last (c : CoreConfiguration D continuation room words)
    (positive : C.tree.array.IsPositive) {T : Set (ComplexSpace n)}
    (fitsT : ∀ sign (j : Fin m) (π : Space j.val) (a : ℝ), π = 0 → a ∈ C.tree.children sign j π → a < 0 →
      ∀ terminal : (PacketLabel.child j π a).1 = Fin.last m,
        T ⊆ (C.coefficient sign ((PacketLabel.child j π a).terminalExponent terminal)).domain) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ p : c.Point,
      ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) p.i p.z → p.t.band.val + 1 = m →
        (D.plan c.Q).working.ordinary.larger ⊆ T → c.Bound 0 p := by
  obtain ⟨far, common, ready⟩ := c.atTargets
  obtain ⟨far', common', _, cover⟩ := exists_response_cover c.O common ready
  obtain ⟨q₁, hq₁⟩ := exists_level_ready (F := F) (H := far') common'
  refine ⟨⌈q₁⌉₊, fun q hq p target last inT => ?_⟩
  have hqr : q₁ ≤ (q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq)
  have fwd : ForwardTarget c.A far' p.i p.z :=
    ⟨target.1, target.2.1, hq₁ q hqr _ _ target.2.2⟩
  have covered := cover p.i p.z fwd
  unfold CoreConfiguration.Bound
  rw [zero_mul]
  refine le_of_eq (Finset.sum_eq_zero fun a ha => ?_)
  obtain ⟨term, negative⟩ := Finset.mem_filter.mp ha
  have here : p.z ∈ (c.O.evaluation p.i).domain p.t.sign (PacketLabel.child p.t.band p.t.prefixValues a) :=
    covered.1 _ _ (Or.inr ⟨_, (D.plan c.Q).child_use p.t p.ht a term, rfl, rfl, rfl,
      Or.inr (Or.inl ⟨rfl, rfl⟩), p.hz⟩)
  have child : a ∈ C.tree.children p.t.sign p.t.band p.t.prefixValues :=
    (((D.plan c.Q).truncation p.t p.ht).exact_terms a).mp term |>.1
  have terminal : (PacketLabel.child p.t.band p.t.prefixValues a).1 = Fin.last m := Fin.ext last
  have inDomain := inT.trans (fitsT p.t.sign p.t.band p.t.prefixValues a p.zero child negative terminal)
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have lastBand : p.t.band = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
  have fits : (D.plan c.Q).working.ordinary.larger ⊆ (C.coefficient p.t.sign (Fin.snoc (0 : Space d) a)).domain := by
    obtain ⟨i, t, ht, sel, zero, word, hword, z, hz⟩ := p
    obtain ⟨sign, band, α, budget⟩ := t
    change band = Fin.last d at lastBand
    subst lastBand
    change α = 0 at zero
    have e := terminalExponent_child_last α zero a terminal
    rw [e] at inDomain
    exact inDomain
  exact norm_eq_zero.mpr (terminalNegativeChild_jet_eq_zero positive (D.plan c.Q) (c.O.evaluation p.i) p.t p.ht
    lastBand p.zero a term negative fits p.word p.hz here)

/-- `ChildDecaySubsequencesJoinWith` along sequences of points at the bands before the last (named premise). -/
def ChildDecaySubsequencesBelowLast (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (room : Set (ComplexSpace n)) (words : PacketRequest m n k b)
    (good : CoreConfiguration D continuation room words → Prop) : Prop :=
  ∀ (c : ℕ → CoreConfiguration D continuation room words) (p : ∀ q, (c q).Point), (∀ q, good (c q)) →
    (∀ q : ℕ, (p q).t.band.val + 1 < m) →
    (∀ q : ℕ, (c q).AnglesBelow (1 / ((q : ℝ) + 1))) →
    (∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
    (∀ q : ℕ, (c q).scaleAt (p q) ≤ 2 * (c q).epsAt (p q) * (c q).joinAt (p q)) →
    (∀ q : ℕ, (q : ℝ) ≤ (c q).joinAt (p q)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K c₀ : ℝ, 0 < K ∧ 0 < c₀ ∧
      ∀ᶠ q in atTop, ∀ a ∈ ((D.plan (c (ψ q)).Q).truncation (p (ψ q)).t (p (ψ q)).ht).terms, a < 0 →
        ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist (p (ψ q)).word →
          ‖(((c (ψ q)).O.evaluation (p (ψ q)).i).raw (p (ψ q)).t.sign
            (PacketLabel.child (p (ψ q)).t.band (p (ψ q)).t.prefixValues a)).jet u (p (ψ q)).z‖ ≤
            K * Real.exp (-c₀ * (c (ψ q)).joinAt (p (ψ q)))

/-- The decay before the last band for a property gives it for every stronger property. -/
theorem ChildDecaySubsequencesBelowLast.mono {good good' : CoreConfiguration D continuation room words → Prop}
    (h : ChildDecaySubsequencesBelowLast D continuation room words good) (imp : ∀ c, good' c → good c) :
    ChildDecaySubsequencesBelowLast D continuation room words good' :=
  fun c p goods => h c p fun q => imp _ (goods q)

/-- The normalized deleted children along sequences of points at the bands before the last, from the decay along
subsequences (`negativeChildSequencesJoinWith_of_subsequences` with the points before the last band). -/
theorem eventually_normalized_of_belowLast {good : CoreConfiguration D continuation room words → Prop}
    (decay : ChildDecaySubsequencesBelowLast D continuation room words good)
    (c : ℕ → CoreConfiguration D continuation room words) (p : ∀ q, (c q).Point) (goods : ∀ q, good (c q))
    (nonlast : ∀ q : ℕ, (p q).t.band.val + 1 < m)
    (angles : ∀ q : ℕ, (c q).AnglesBelow (1 / ((q : ℝ) + 1)))
    (targets : ∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z)
    (scale : ∀ q : ℕ, (c q).scaleAt (p q) ≤ 2 * (c q).epsAt (p q) * (c q).joinAt (p q))
    (joins : ∀ q : ℕ, (q : ℝ) ≤ (c q).joinAt (p q)) :
    ∀ᶠ q in atTop, (c q).ChildrenNormalized (p q) := by
  refine eventually_of_further_subsequence (fun q => (c q).ChildrenNormalized (p q)) (fun φ hφ => ?_)
  have anglesφ : ∀ q : ℕ, (c (φ q)).AnglesBelow (1 / ((q : ℝ) + 1)) := fun q =>
    (angles (φ q)).mono (one_div_le_one_div_of_le (by positivity)
      (by have := hφ.id_le q; exact_mod_cast Nat.add_le_add_right this 1))
  have targetsφ : ∀ q : ℕ, ForwardTarget (c (φ q)).A (rateGapLevelThreshold m (q : ℝ))
      (p (φ q)).i (p (φ q)).z := fun q =>
    (targets (φ q)).level_mono (by exact_mod_cast hφ.id_le q)
  have joinsφ : ∀ q : ℕ, (q : ℝ) ≤ (c (φ q)).joinAt (p (φ q)) := fun q =>
    le_trans (by exact_mod_cast hφ.id_le q) (joins (φ q))
  obtain ⟨ψ, hψ, K, c₀, hK, hc, small⟩ :=
    decay (fun q => c (φ q)) (fun q => p (φ q)) (fun q => goods (φ q)) (fun q => nonlast (φ q)) anglesφ targetsφ
      (fun q => scale (φ q)) joinsφ
  refine ⟨ψ, hψ, ?_⟩
  have anglesφψ : ∀ q : ℕ, (c (φ (ψ q))).AnglesBelow (1 / ((q : ℝ) + 1)) := fun q =>
    (anglesφ (ψ q)).mono (one_div_le_one_div_of_le (by positivity)
      (by have := hψ.id_le q; exact_mod_cast Nat.add_le_add_right this 1))
  have far : Tendsto (fun q => (c (φ (ψ q))).joinAt (p (φ (ψ q)))) atTop atTop :=
    tendsto_atTop_mono (fun q => le_trans (by exact_mod_cast hψ.id_le q) (joinsφ (ψ q)))
      tendsto_natCast_atTop_atTop
  exact eventually_normalized_of_decay (fun q => c (φ (ψ q))) (fun q => p (φ (ψ q))) anglesφψ
    (fun q => scale (φ (ψ q))) hK hc far small

/-- The sequence statement of the deleted children from their decay at the bands before the last, for configurations
whose working requests have their larger rooms in the coefficient domains of the negative terminal children of the zero
prefixes: along a sequence, infinitely many points before the last band give a subsequence read by the decay, and
otherwise the points eventually lie at the last band, where the deleted children vanish.
Source: `03-separation.tex:1335–1354`; `04-calculus.tex:494–558`. -/
theorem negativeSequencesWith_of_belowLast (positive : C.tree.array.IsPositive) {T : Set (ComplexSpace n)}
    (fitsT : ∀ sign (j : Fin m) (π : Space j.val) (a : ℝ), π = 0 → a ∈ C.tree.children sign j π → a < 0 →
      ∀ terminal : (PacketLabel.child j π a).1 = Fin.last m,
        T ⊆ (C.coefficient sign ((PacketLabel.child j π a).terminalExponent terminal)).domain)
    {good : CoreConfiguration D continuation room words → Prop}
    (decay : ChildDecaySubsequencesBelowLast D continuation room words good)
    (inT : ∀ c, good c → (D.plan c.Q).working.ordinary.larger ⊆ T) :
    NegativeSequencesWith D continuation room words good := by
  classical
  choose q₀ hq₀ using fun c : CoreConfiguration D continuation room words => c.exists_level_bound
  choose q₁ hq₁ using fun c : CoreConfiguration D continuation room words => c.exists_level_scale
  choose q₂ hq₂ using fun c : CoreConfiguration D continuation room words => c.exists_level_join
  choose q₃ hq₃ using fun c : CoreConfiguration D continuation room words => c.exists_level_last positive fitsT
  refine ⟨fun c q => max q (max (q₀ c) (max (q₁ c) (max (q₂ c) (q₃ c)))), fun c p goods angles targets => ⟨1, ?_⟩⟩
  have targets' : ∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (q : ℝ)) (p q).i
      (p q).z := fun q =>
    ⟨(targets q).1, (targets q).2.1, rateGapLevelThreshold_ready_mono
      (by exact_mod_cast le_max_left q (max (q₀ (c q)) (max (q₁ (c q)) (max (q₂ (c q)) (q₃ (c q))))))
      (targets q).2.2⟩
  have scale : ∀ q : ℕ, (c q).scaleAt (p q) ≤ 2 * (c q).epsAt (p q) * (c q).joinAt (p q) := fun q =>
    hq₁ (c q) _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (p q) (targets q)
  have joins : ∀ q : ℕ, (q : ℝ) ≤ (c q).joinAt (p q) := fun q => by
    have h := hq₂ (c q) _ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))) (p q) (targets q)
    refine le_trans ?_ h
    exact_mod_cast le_max_left q (max (q₀ (c q)) (max (q₁ (c q)) (max (q₂ (c q)) (q₃ (c q)))))
  refine eventually_of_further_subsequence (fun q => (c q).Bound 1 (p q)) (fun φ hφ => ?_)
  by_cases frequent : ∃ᶠ q in atTop, (p (φ q)).t.band.val + 1 < m
  · obtain ⟨χ, hχ, nonlast⟩ := Filter.extraction_of_frequently_atTop frequent
    have hρ : StrictMono (fun q => φ (χ q)) := hφ.comp hχ
    have anglesρ : ∀ q : ℕ, (c (φ (χ q))).AnglesBelow (1 / ((q : ℝ) + 1)) := fun q =>
      (angles (φ (χ q))).mono (one_div_le_one_div_of_le (by positivity)
        (by have := hρ.id_le q; exact_mod_cast Nat.add_le_add_right this 1))
    have targetsρ : ∀ q : ℕ, ForwardTarget (c (φ (χ q))).A
        (rateGapLevelThreshold m (q : ℝ)) (p (φ (χ q))).i (p (φ (χ q))).z := fun q =>
      (targets' (φ (χ q))).level_mono (by exact_mod_cast hρ.id_le q)
    have joinsρ : ∀ q : ℕ, (q : ℝ) ≤ (c (φ (χ q))).joinAt (p (φ (χ q))) := fun q =>
      le_trans (by exact_mod_cast hρ.id_le q) (joins (φ (χ q)))
    have normalized := eventually_normalized_of_belowLast decay (fun q => c (φ (χ q))) (fun q => p (φ (χ q)))
      (fun q => goods _) nonlast anglesρ targetsρ (fun q => scale _) joinsρ
    refine ⟨χ, hχ, normalized.mono fun q hq => ?_⟩
    exact hq₀ (c (φ (χ q))) _ ((le_max_left _ _).trans (le_max_right _ _)) (p (φ (χ q))) (targets (φ (χ q))) hq
  · rw [Filter.not_frequently] at frequent
    refine ⟨id, strictMono_id, frequent.mono fun q hq => ?_⟩
    have last : (p (φ q)).t.band.val + 1 = m := by have := (p (φ q)).t.band.isLt; omega
    exact (hq₃ (c (φ q)) _ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))) (p (φ q)) (targets (φ q)) last (inT _ (goods _))).trans
      (mul_le_mul_of_nonneg_right zero_le_one (Real.exp_pos _).le)

/-- `negativeCoreAsked_of_sequences` with the room inside a given open neighbourhood `T` of the germ, read along the
configurations whose working requests have their larger rooms in `T`. -/
theorem negativeCoreAsked_of_sequencesIn {T : Set (ComplexSpace n)} (Topen : IsOpen T) (Tgerm : complexify b ∈ T)
    (sequences : C.tree.array.IsPositive → ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
      ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
        (room : Set (ComplexSpace n)), IsOpen room ∧ complexify b ∈ room ∧
        ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
          J ≤ words.jetOrder → J ≤ words.taylorOrder →
          NegativeSequencesWith D continuation room words
            (fun c => (c.Demands E ∧ c.Asked) ∧ (D.plan c.Q).working.ordinary.larger ⊆ T)) :
    NegativeCoreAsked D continuation := by
  intro positive _ request germ asked
  obtain ⟨J, E, room, roomOpen, roomGerm, serve⟩ := sequences positive request germ asked
  refine ⟨J, E, room ∩ T, roomOpen.inter Topen, ⟨roomGerm, Tgerm⟩,
    fun words keeps inside jet taylor => ⟨0, fun bound => ?_⟩⟩
  obtain ⟨level, along⟩ := serve words keeps inside jet taylor
  obtain ⟨ceiling, pos, uniform⟩ := ceiling_of_sequences_at
    (Cfg := CoreConfiguration D continuation room words) (Pt := CoreConfiguration.Point)
    (fun x c => c.AnglesBelow x ∧ ((c.Demands E ∧ c.Asked) ∧ (D.plan c.Q).working.ordinary.larger ⊆ T))
    (fun c q p => ForwardTarget c.A (rateGapLevelThreshold m q) p.i p.z)
    (fun c K p => c.Bound K p)
    (fun c K K' p hK bound => bound.trans
      (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le))
    level (fun c p good targets => along c p (fun q => (good q).2) (fun q => (good q).1) targets)
  refine ⟨fun _ => ceiling, fun _ => pos, fun request' before retained joinGaps =>
    ⟨ceiling, 1, pos, one_pos, ?_⟩⟩
  intro demand Q W refines ready working jetBound taylorBound closed _ angles coefficients agree labels demands ι A seed
    covers angular carried cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets askedO
  let c : CoreConfiguration D continuation room words :=
    { request' := request', before := before, joinGaps := joinGaps, demand := demand, Q := Q, refines := refines,
      ready := ready, working := working, bound := bound, jetBound := jetBound, taylorBound := taylorBound,
      closed := closed.trans inter_subset_left, backstep := working.2.2.2.2.2.2.2.2.2.2.1,
      coefficients := coefficients,
      agree := agree, labels := labels, ι := ι, A := A, seed := seed, covers := covers, angular := angular,
      carried := carried, cap := cap, rooms := rooms, taylor := taylor, rateGap := rateGap, O := O,
      keeps := keepsO, accepts := accepts, roomsO := roomsO, taylorO := taylorO, cuts := cuts, atTargets := atTargets }
  obtain ⟨K, q₀, bound⟩ := uniform c
    ⟨⟨retained, angles⟩, ⟨demands, askedO⟩, subset_closure.trans (closed.trans inter_subset_right)⟩
  refine ⟨max K 0, rateGapLevelThreshold m q₀, le_max_right _ _, rateGapLevelThreshold_commonFar A q₀,
    fun i t ht sel zero word hword z hz target => ?_⟩
  exact (bound ⟨i, t, ht, sel, zero, word, hword, z, hz⟩ target).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- The decay of the deleted children at the bands before the last (named premise): on a positive packet, for every
request at the germ and finite set of words, an order, a list of requests and a room, such that along the sequences of
configurations which ask the demands of the list and grow on the asked requests, the deleted children read at points
before the last band decay along subsequences. -/
def NegativeDecayBelowLast (D : PacketData C) (continuation : RoomComplexPathSupply C D) : Prop :=
  C.tree.array.IsPositive → ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
      (room : Set (ComplexSpace n)), IsOpen room ∧ complexify b ∈ room ∧
      ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
        J ≤ words.jetOrder → J ≤ words.taylorOrder →
        ChildDecaySubsequencesBelowLast D continuation room words (fun c => c.Demands E ∧ c.Asked)

/-- The part of the analytic core on the deleted children with the demands, from their decay at the bands before the
last: the room is taken inside the coefficient domains of the negative terminal children of the zero prefixes, where
the deleted children of the last band vanish. Source: `04-calculus.tex:95–109,494–558,569–586`. -/
theorem negativeCoreAsked_of_belowLast (decay : NegativeDecayBelowLast D continuation) :
    NegativeCoreAsked D continuation := by
  obtain ⟨T, Topen, Tgerm, fitsT⟩ := exists_terminalChildren_room C 0
  refine negativeCoreAsked_of_sequencesIn Topen Tgerm fun positive request germ asked => ?_
  obtain ⟨J, E, room, roomOpen, roomGerm, serve⟩ := decay positive request germ asked
  exact ⟨J, E, room, roomOpen, roomGerm, fun words keeps inside jet taylor =>
    negativeSequencesWith_of_belowLast positive fitsT
      ((serve words keeps inside jet taylor).mono fun _ h => h.1) fun _ h => h.2⟩

/-- With one band no point lies before the last band, so the decay at the bands before the last holds. -/
theorem negativeDecayBelowLast_of_one (one : m = 1) : NegativeDecayBelowLast D continuation := by
  intro _ _ _ _
  refine ⟨0, [], univ, isOpen_univ, mem_univ _, fun words _ _ _ _ => ?_⟩
  intro c p _ nonlast
  have := nonlast 0
  omega

#print axioms terminalExponent_child_last
#print axioms CoreConfiguration.exists_level_last
#print axioms ChildDecaySubsequencesBelowLast
#print axioms ChildDecaySubsequencesBelowLast.mono
#print axioms eventually_normalized_of_belowLast
#print axioms negativeSequencesWith_of_belowLast
#print axioms negativeCoreAsked_of_sequencesIn
#print axioms NegativeDecayBelowLast
#print axioms negativeCoreAsked_of_belowLast
#print axioms negativeDecayBelowLast_of_one

end Hilbert16.CleanRoom
