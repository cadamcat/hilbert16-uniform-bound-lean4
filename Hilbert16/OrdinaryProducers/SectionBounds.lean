import Mathlib.Analysis.Calculus.FDeriv.Congr
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionEval
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.OrdinaryProducers.SectionTest
/-!
# Old tests of a pulled-back request

A test of `pullbackPacketRequest W` takes ordinary values in the preimage of
`W`'s room, so the zero section sends it to a test of `W` itself. The lower
evaluation keeps an old representative. Its full independent jet, including
directions off the section, is the jet of that representative.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {n k : ℕ}

/-- Independent jets agree on an open set where the two functions agree. -/
theorem complexIndependentJet_eqOn {d : ℕ}
    (word : List (ComplexDerivativeSlot d))
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hfg : EqOn f g U) :
    EqOn (complexIndependentJet word f) (complexIndependentJet word g) U := by
  induction word with
  | nil =>
    simpa [complexIndependentJet] using hfg
  | cons s rest ih =>
    intro x hx
    obtain ⟨j, imag⟩ := s
    have hnear : complexIndependentJet rest f =ᶠ[𝓝 x] complexIndependentJet rest g := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    simp only [complexIndependentJet]
    rw [Filter.EventuallyEq.fderiv_eq hnear]

/-- A test of the pulled-back request is a test of the old request.
The ordinary value travels on the zero section, and that section lands in
the old room exactly because the lower value lies in its preimage. -/
def sectionPacketTest {m : ℕ} {F : FlagSignature m k}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (T : PacketTest F n (0 : Space n) (pullbackPacketRequest W)) :
    PacketTest F (n + 1) (0 : Space (n + 1)) W where
  path := T.path
  ordinary := thickenOrdinaryTest T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := by
    simpa [pullbackPacketRequest] using T.geometry_order
  side_weight_guard := by
    simpa [pullbackPacketRequest] using T.side_weight_guard
  join_epsilon_guard := by
    simpa [pullbackPacketRequest] using T.join_epsilon_guard
  full_ordinary_range := by
    intro sign j z hz _
    obtain ⟨hdom, hval⟩ := T.room_ordinary_range hz
    refine ⟨hdom, ?_⟩
    change complexOrdinarySection n (T.ordinary.value z) ∈ W.ordinary.larger
    simpa [pullbackPacketRequest, pullbackOrdinaryRoom, mem_preimage] using hval
  backstep_room := by
    simpa [pullbackPacketRequest, thickenOrdinaryTest] using T.backstep_room
  path_backstep := by
    simpa [pullbackPacketRequest] using T.path_backstep
  geometry_backstep := T.geometry_backstep

theorem sectionPacketTest_input {m : ℕ} {F : FlagSignature m k}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (T : PacketTest F n (0 : Space n) (pullbackPacketRequest W)) (z : ℂ) :
    (sectionPacketTest T).input z = complexZeroSection n k (T.input z) := by
  funext i
  rw [show (sectionPacketTest T).input z =
      Fin.append ((thickenOrdinaryTest T.ordinary).value z)
        (fun j => Complex.exp (T.path.freeLog z j)) from rfl]
  rw [show T.input z =
      Fin.append (T.ordinary.value z) (fun j => Complex.exp (T.path.freeLog z j)) from rfl]
  rw [thickenOrdinaryTest_value, complexOrdinarySection_apply, complexZeroSection_apply]
  refine Fin.addCases (fun j => ?_) (fun t => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.append_left, Fin.append_left, Fin.snoc_last, Fin.snoc_last]
    · rw [Fin.append_left, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.append_left]
  · rw [Fin.append_right, Fin.append_right, Fin.append_right]

/-- One old representative witnessing the lower jet at a single path point. -/
theorem push_local_witness {Tag : Type}
    {g : LiftedFunction Tag ((n + 1) + k)}
    {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E : LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D input)
    {z : ℂ} (hz : z ∈ D) :
    ∃ r : g.Representative,
      g.tag r = E.lift ∧
      input z ∈ (g.linearPullback (complexZeroSection n k)).domain r ∧
      ∀ word, E.jet word z =
        complexIndependentJet word
          ((g.linearPullback (complexZeroSection n k)).value r) (input z) := by
  obtain ⟨W, r, _, hzW, htag, hjet⟩ := E.locally_represented z hz
  refine ⟨r, htag, (hjet z ⟨hzW, hz⟩).1, ?_⟩
  intro word
  exact (hjet z ⟨hzW, hz⟩).2 word

/-- The old jet of one word, chosen in `ℂ`. On the lower domain it is the jet of
an old representative of the pulled evaluation. Membership in that domain is
not decidable, and a representative type need not be inhabited, so the value
is an epsilon term in `ℂ`. -/
noncomputable def pushJet {Tag : Type}
    {g : LiftedFunction Tag ((n + 1) + k)}
    {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E : LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D input)
    (word : List (ComplexDerivativeSlot ((n + 1) + k))) (z : ℂ) : ℂ :=
  Classical.epsilon fun c =>
    ∃ r : g.Representative,
      g.tag r = E.lift ∧
      input z ∈ (g.linearPullback (complexZeroSection n k)).domain r ∧
      (∀ word', E.jet word' z =
        complexIndependentJet word'
          ((g.linearPullback (complexZeroSection n k)).value r) (input z)) ∧
      c = complexIndependentJet word (g.value r) (complexZeroSection n k (input z))

theorem pushJet_spec {Tag : Type}
    {g : LiftedFunction Tag ((n + 1) + k)}
    {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E : LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D input)
    {z : ℂ} (hz : z ∈ D)
    (word : List (ComplexDerivativeSlot ((n + 1) + k))) :
    ∃ r : g.Representative,
      g.tag r = E.lift ∧
      input z ∈ (g.linearPullback (complexZeroSection n k)).domain r ∧
      (∀ word', E.jet word' z =
        complexIndependentJet word'
          ((g.linearPullback (complexZeroSection n k)).value r) (input z)) ∧
      pushJet E word z =
        complexIndependentJet word (g.value r) (complexZeroSection n k (input z)) := by
  have hexists :
      ∃ c : ℂ, ∃ r : g.Representative,
        g.tag r = E.lift ∧
        input z ∈ (g.linearPullback (complexZeroSection n k)).domain r ∧
        (∀ word', E.jet word' z =
          complexIndependentJet word'
            ((g.linearPullback (complexZeroSection n k)).value r) (input z)) ∧
        c = complexIndependentJet word (g.value r)
          (complexZeroSection n k (input z)) := by
    obtain ⟨r, htag, hdom, hjet⟩ := push_local_witness E hz
    exact ⟨complexIndependentJet word (g.value r) (complexZeroSection n k (input z)),
      r, htag, hdom, hjet, rfl⟩
  simpa [pushJet] using Classical.epsilon_spec hexists

theorem pushJet_embed {Tag : Type}
    {g : LiftedFunction Tag ((n + 1) + k)}
    {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E : LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D input)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ D) :
    pushJet E (word.map (embedZeroSectionSlot n k)) z = E.jet word z := by
  obtain ⟨r, _, hdom, hjet, hval⟩ :=
    pushJet_spec E hz (word.map (embedZeroSectionSlot n k))
  rw [hval]
  have hsec :
      complexIndependentJet word
        (fun y => g.value r (complexZeroSection n k y)) (input z) =
      complexIndependentJet (word.map (embedZeroSectionSlot n k)) (g.value r)
        (complexZeroSection n k (input z)) := by
    simpa using
      (complexIndependentJet_zeroSection_on word
        (g.domain_open r) (g.smooth r)
        ((g.domain_open r).preimage (complexZeroSection n k).continuous)
        (mapsTo_preimage (complexZeroSection n k) (g.domain r))
        (by simpa [LiftedFunction.linearPullback] using hdom))
  rw [← hsec]
  exact (hjet word).symm

/-- Two lower evaluations of one pulled function, with one common lift, determine
the same old jet at every point of the domain. -/
theorem pushJet_agree {Tag : Type}
    {g : LiftedFunction Tag ((n + 1) + k)}
    {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E E' : LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D input)
    (hlift : E.lift = E'.lift)
    (word : List (ComplexDerivativeSlot ((n + 1) + k))) {z : ℂ} (hz : z ∈ D) :
    pushJet E word z = pushJet E' word z := by
  obtain ⟨r, htag, hdom, _, hval⟩ := pushJet_spec E hz word
  obtain ⟨r', htag', hdom', _, hval'⟩ := pushJet_spec E' hz word
  rw [hval, hval']
  have hpoint : complexZeroSection n k (input z) ∈ g.domain r ∩ g.domain r' := by
    refine ⟨?_, ?_⟩
    · simpa [LiftedFunction.linearPullback] using hdom
    · simpa [LiftedFunction.linearPullback] using hdom'
  exact complexIndependentJet_eqOn word
    ((g.domain_open r).inter (g.domain_open r'))
    (g.overlap r r' (htag.trans (hlift.trans htag'.symm))) hpoint

/-- Restore an old lifted evaluation along the zero section.
Jets are the independent jets of the retained representative. -/
noncomputable def pushLiftedEvaluation {Tag : Type}
    {g : LiftedFunction Tag ((n + 1) + k)}
    {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E : LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D input) :
    LiftedEvaluation g D (fun z => complexZeroSection n k (input z)) where
  lift := E.lift
  jet := pushJet E
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hjet⟩ := E.locally_represented z hz
    refine ⟨W, r, hW, hzW, htag, ?_⟩
    intro w hw
    obtain ⟨hdom, _⟩ := hjet w hw
    refine ⟨by simpa [LiftedFunction.linearPullback] using hdom, ?_⟩
    intro word
    have hwD : w ∈ D := hw.2
    obtain ⟨r0, htag0, hdom0, _, hval⟩ := pushJet_spec E hwD word
    rw [hval]
    have htagr : g.tag r = E.lift := by
      simpa [LiftedFunction.linearPullback] using htag
    have hpoint : complexZeroSection n k (input w) ∈ g.domain r0 ∩ g.domain r := by
      refine ⟨?_, ?_⟩
      · simpa [LiftedFunction.linearPullback] using hdom0
      · simpa [LiftedFunction.linearPullback] using hdom
    exact complexIndependentJet_eqOn word
      ((g.domain_open r0).inter (g.domain_open r))
      (g.overlap r0 r (htag0.trans htagr.symm)) hpoint

/-- The same comparison, when the two evaluations are recorded on different
path domains. -/
theorem pushJet_agree_domains {Tag : Type}
    {g : LiftedFunction Tag ((n + 1) + k)}
    {D D' : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E : LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D input)
    (E' : LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D' input)
    (hlift : E.lift = E'.lift)
    (word : List (ComplexDerivativeSlot ((n + 1) + k))) {z : ℂ}
    (hz : z ∈ D) (hz' : z ∈ D') :
    pushJet E word z = pushJet E' word z := by
  obtain ⟨r, htag, hdom, _, hval⟩ := pushJet_spec E hz word
  obtain ⟨r', htag', hdom', _, hval'⟩ := pushJet_spec E' hz' word
  rw [hval, hval']
  have hpoint : complexZeroSection n k (input z) ∈ g.domain r ∩ g.domain r' := by
    refine ⟨?_, ?_⟩
    · simpa [LiftedFunction.linearPullback] using hdom
    · simpa [LiftedFunction.linearPullback] using hdom'
  exact complexIndependentJet_eqOn word
    ((g.domain_open r).inter (g.domain_open r'))
    (g.overlap r r' (htag.trans (hlift.trans htag'.symm))) hpoint

/-- Move an evaluation along an equality of lifted functions. -/
def castLiftedEvaluation {Tag : Type} {d : ℕ}
    {g g' : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g = g') (E : LiftedEvaluation g D input) :
    LiftedEvaluation g' D input :=
  h ▸ E

theorem castLiftedEvaluation_lift {Tag : Type} {d : ℕ}
    {g g' : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g = g') (E : LiftedEvaluation g D input) :
    (castLiftedEvaluation h E).lift = E.lift := by
  subst h
  rfl

theorem castLiftedEvaluation_jet {Tag : Type} {d : ℕ}
    {g g' : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g = g') (E : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot d)) (z : ℂ) :
    (castLiftedEvaluation h E).jet word z = E.jet word z := by
  subst h
  rfl

theorem pushJet_cast {Tag : Type}
    {g g' : LiftedFunction Tag ((n + 1) + k)}
    (h : g = g')
    {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E : LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D input)
    (word : List (ComplexDerivativeSlot ((n + 1) + k))) (z : ℂ) :
    pushJet (castLiftedEvaluation
      (congrArg (LiftedFunction.linearPullback (complexZeroSection n k)) h) E) word z =
      pushJet E word z := by
  subst h
  rfl

/-- Push a lower evaluation and read it on an input equal to the section. -/
def pushSectionLiftedEvaluation {Tag : Type}
    {g : LiftedFunction Tag ((n + 1) + k)}
    {D : Set ℂ} {base : ℂ → ComplexSpace (n + k)}
    {input : ℂ → ComplexSpace ((n + 1) + k)}
    (h : input = fun z => complexZeroSection n k (base z))
    (E : LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D base) :
    LiftedEvaluation g D input :=
  realignLiftedEvaluation h.symm (pushLiftedEvaluation E)

theorem pushSectionLiftedEvaluation_jet_embed {Tag : Type}
    {g : LiftedFunction Tag ((n + 1) + k)}
    {D : Set ℂ} {base : ℂ → ComplexSpace (n + k)}
    {input : ℂ → ComplexSpace ((n + 1) + k)}
    (h : input = fun z => complexZeroSection n k (base z))
    (E : LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D base)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ D) :
    (pushSectionLiftedEvaluation h E).jet (word.map (embedZeroSectionSlot n k)) z =
      E.jet word z := by
  change pushJet E (word.map (embedZeroSectionSlot n k)) z = E.jet word z
  exact pushJet_embed E word hz

theorem pushSectionLiftedEvaluation_jet {Tag : Type}
    {g : LiftedFunction Tag ((n + 1) + k)}
    {D : Set ℂ} {base : ℂ → ComplexSpace (n + k)}
    {input : ℂ → ComplexSpace ((n + 1) + k)}
    (h : input = fun z => complexZeroSection n k (base z))
    (E : LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D base)
    (word : List (ComplexDerivativeSlot ((n + 1) + k))) (z : ℂ) :
    (pushSectionLiftedEvaluation h E).jet word z = pushJet E word z := rfl

/-- The current background and the zero-prefix background raw have the same
old jet. `background_raw_identity` identifies the two lifted functions, and
two evaluations with one lift determine one jet of the retained representative. -/
theorem pushSectionBackgroundJet {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {T : PacketTest F n (0 : Space n) (pullbackPacketRequest W)}
    (E : PacketEvaluation (pullbackCore C) T)
    (l : Fin m) (sign : Bool) (j : Fin m)
    (word : List (ComplexDerivativeSlot ((n + 1) + k))) (z : ℂ)
    (hz : z ∈ ((sectionPacketTest T).geometry.room sign j).domain) :
    (pushSectionLiftedEvaluation (funext (sectionPacketTest_input T))
        (E.backgroundRaw l sign ⟨j.castSucc, 0⟩)).jet word z =
      (pushSectionLiftedEvaluation (funext (sectionPacketTest_input T))
        (show LiftedEvaluation ((pullbackCore C).background sign j l)
            ((sectionPacketTest T).geometry.room sign j).domain T.input from
          E.background sign j l)).jet word z := by
  have hzT : z ∈ (T.geometry.room sign j).domain := by
    simpa [sectionPacketTest] using hz
  have hzRaw : z ∈ E.backgroundRawDomain l sign ⟨j.castSucc, 0⟩ :=
    E.background_zero_prefix l sign j hzT
  let Eb : LiftedEvaluation
      ((C.background sign j l).linearPullback (complexZeroSection n k))
      (T.geometry.room sign j).domain T.input :=
    E.background sign j l
  let Er : LiftedEvaluation
      (((C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩).linearPullback
        (complexZeroSection n k))
      (E.backgroundRawDomain l sign ⟨j.castSucc, 0⟩) T.input :=
    E.backgroundRaw l sign ⟨j.castSucc, 0⟩
  have hRaw :
      (pushSectionLiftedEvaluation (funext (sectionPacketTest_input T))
        (E.backgroundRaw l sign ⟨j.castSucc, 0⟩)).jet word z =
        pushJet Er word z :=
    pushSectionLiftedEvaluation_jet (funext (sectionPacketTest_input T)) Er word z
  have hBack :
      (pushSectionLiftedEvaluation (funext (sectionPacketTest_input T))
        (show LiftedEvaluation ((pullbackCore C).background sign j l)
            ((sectionPacketTest T).geometry.room sign j).domain T.input from
          E.background sign j l)).jet word z =
        pushJet Eb word z :=
    pushSectionLiftedEvaluation_jet (funext (sectionPacketTest_input T)) Eb word z
  have hbase : C.background sign j l =
      (C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩ :=
    C.background_raw_identity sign j l
  have hlift : Eb.lift =
      (castLiftedEvaluation
        (congrArg (LiftedFunction.linearPullback (complexZeroSection n k)) hbase.symm)
        Er).lift := by
    rw [castLiftedEvaluation_lift]
    exact (E.background_lift sign j l).trans
      (E.backgroundRaw_lift l sign j (0 : Space j.val)).symm
  have hagree := pushJet_agree_domains Eb
    (castLiftedEvaluation
      (congrArg (LiftedFunction.linearPullback (complexZeroSection n k)) hbase.symm)
      Er)
    hlift word hzT hzRaw
  rw [pushJet_cast hbase.symm Er word z] at hagree
  exact (hRaw.trans hagree.symm).trans hBack.symm

/-- The lower evaluation of a pulled-back test pushes to an evaluation of
the old core on `sectionPacketTest`. Jets off the section are recovered
from the retained representative. -/
def pushPacketEvaluation {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {T : PacketTest F n (0 : Space n) (pullbackPacketRequest W)}
    (E : PacketEvaluation (pullbackCore C) T) :
    PacketEvaluation C (sectionPacketTest T) where
  domain := E.domain
  domain_open := E.domain_open
  raw sign α :=
    pushSectionLiftedEvaluation (funext (sectionPacketTest_input T)) (E.raw sign α)
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := fun sign j α hmem => E.requested_band sign j α hmem
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := by
    intro sign j α
    simpa [pushSectionLiftedEvaluation, realignLiftedEvaluation, pushLiftedEvaluation] using
      E.raw_lift sign j α
  background sign j l :=
    pushSectionLiftedEvaluation (funext (sectionPacketTest_input T))
      (show LiftedEvaluation ((pullbackCore C).background sign j l)
          ((sectionPacketTest T).geometry.room sign j).domain T.input from
        E.background sign j l)
  logarithm sign j l :=
    pushSectionLiftedEvaluation (funext (sectionPacketTest_input T))
      (show LiftedEvaluation ((pullbackCore C).logarithm sign j l)
          ((sectionPacketTest T).geometry.room sign j).domain T.input from
        E.logarithm sign j l)
  background_lift := by
    intro sign j l
    simpa [pushSectionLiftedEvaluation, realignLiftedEvaluation, pushLiftedEvaluation] using
      E.background_lift sign j l
  logarithm_lift := by
    intro sign j l
    simpa [pushSectionLiftedEvaluation, realignLiftedEvaluation, pushLiftedEvaluation] using
      E.logarithm_lift sign j l
  background_identity := by
    intro sign j l z hz
    have hzT : z ∈ (T.geometry.room sign j).domain := by
      simpa [sectionPacketTest] using hz
    exact (pushSectionLiftedEvaluation_jet_embed (funext (sectionPacketTest_input T))
      (E.background sign j l) [] hzT).trans
      (E.background_identity sign j l z hzT)
  logarithm_identity := by
    intro sign j l z hz
    have hzT : z ∈ (T.geometry.room sign j).domain := by
      simpa [sectionPacketTest] using hz
    exact (pushSectionLiftedEvaluation_jet_embed (funext (sectionPacketTest_input T))
      (E.logarithm sign j l) [] hzT).trans
      (E.logarithm_identity sign j l z hzT)
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α :=
    pushSectionLiftedEvaluation (funext (sectionPacketTest_input T))
      (E.backgroundRaw l sign α)
  backgroundRaw_lift := by
    intro l sign j α
    simpa [pushSectionLiftedEvaluation, realignLiftedEvaluation, pushLiftedEvaluation] using
      E.backgroundRaw_lift l sign j α
  terminalLift := E.terminalLift
  raw_terminal_lift := by
    intro sign ν
    simpa [pushSectionLiftedEvaluation, realignLiftedEvaluation, pushLiftedEvaluation] using
      E.raw_terminal_lift sign ν
  backgroundRaw_terminal_lift := by
    intro l sign ν
    simpa [pushSectionLiftedEvaluation, realignLiftedEvaluation, pushLiftedEvaluation] using
      E.backgroundRaw_terminal_lift l sign ν
  background_zero_prefix := by
    intro l sign j
    simpa [sectionPacketTest] using E.background_zero_prefix l sign j
  background_zero_value := by
    intro l sign j word z hz
    exact pushSectionBackgroundJet E l sign j word z hz
  requested_domains := fun u hu => E.requested_domains u hu
  cutoffDomain := E.cutoffDomain
  cutoff c :=
    pushSectionLiftedEvaluation (funext (sectionPacketTest_input T)) (E.cutoff c)

theorem pushLiftedEvaluation_jet_embed {Tag : Type}
    {g : LiftedFunction Tag ((n + 1) + k)}
    {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E : LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D input)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ D) :
    (pushLiftedEvaluation E).jet (word.map (embedZeroSectionSlot n k)) z =
      E.jet word z := by
  simpa [pushLiftedEvaluation] using pushJet_embed E word hz

#print axioms complexIndependentJet_eqOn
#print axioms sectionPacketTest
#print axioms sectionPacketTest_input
#print axioms push_local_witness
#print axioms pushJet
#print axioms pushJet_spec
#print axioms pushJet_embed
#print axioms pushJet_agree
#print axioms pushJet_agree_domains
#print axioms castLiftedEvaluation
#print axioms castLiftedEvaluation_lift
#print axioms castLiftedEvaluation_jet
#print axioms pushJet_cast
#print axioms pushSectionLiftedEvaluation
#print axioms pushSectionLiftedEvaluation_jet_embed
#print axioms pushSectionLiftedEvaluation_jet
#print axioms pushSectionBackgroundJet
#print axioms pushPacketEvaluation
#print axioms pushLiftedEvaluation
#print axioms pushLiftedEvaluation_jet_embed

end Hilbert16.OrdinaryProducers
