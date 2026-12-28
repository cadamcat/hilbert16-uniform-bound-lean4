import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PassiveCoherence
import Hilbert16.CleanRoom.SectionCoherence
import Hilbert16.OrdinaryPacketPackages.Affine.Coherence
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Sources
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-! # Coherence under an affine change, for every plan

A plan of the affine core is read on the old core at the pullback of its working request by the inverse change, with
no comparisons. A family of a new working request is carried to that request by the inverse change; an evaluation of
the affine core along a new test is an evaluation of the old core along the carried test, with the jets expanded by the
inverse change. The old coherence identifies the old germs at the carried inputs, and the germs pull back along the
continuous affine change of inputs. So the coherence of a core at one order, for every plan, gives that of its affine
change at the same order, for every plan.
Source: `04-calculus.tex:223–231,662–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.AffineListed

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n} (L : Space n ≃L[ℝ] Space n)

/-! ### Tests carried by the inverse change -/

theorem backTest_input {W : PacketRequest m n k c} (T : PacketTest F n c W) (z : ℂ) :
    complexAffinePacketInput k b c L (T.input z) = (pullPacketTest c b L.symm T).input z := by
  rw [← pullPacketTest_input c b L.symm T z, complexAffinePacketInput_right_inv]

theorem realJet_back_reference {W : PacketRequest m n k c} (T : PacketTest F n c W) {u : ℝ}
    (hu : (u : ℂ) ∈ T.ordinary.domain) (j : Fin n) {a : ℕ} (ha : 0 < a) :
    realJet a (fun v => ((pullPacketTest c b L.symm T).ordinary.real_reference v j : ℂ)) u =
      ∑ i, ((L.symm.symm.toContinuousLinearMap (Pi.single i 1) j : ℝ) : ℂ) *
        realJet a (fun v => (T.ordinary.real_reference v i : ℂ)) u :=
  realJet_affine_image (testRealDomain_open T.ordinary) hu (testReference_smooth T.ordinary)
    (b - L.symm.symm c) L.symm.symm.toContinuousLinearMap j ha

/-- Finite-jet equivalence of new tests at a real point of both ordinary domains gives finite-jet equivalence of the
carried tests. -/
theorem testsJetEquivalent_back {W W' : PacketRequest m n k c} {T : PacketTest F n c W}
    {U : PacketTest F n c W'} {r : ℕ} {z : ℂ} (hT : (z.re : ℂ) ∈ T.ordinary.domain)
    (hU : (z.re : ℂ) ∈ U.ordinary.domain) (h : TestsJetEquivalent r T U z) :
    TestsJetEquivalent r (pullPacketTest c b L.symm T) (pullPacketTest c b L.symm U) z := by
  obtain ⟨hfree, hval, hjet⟩ := h
  refine ⟨hfree, ?_, ?_⟩
  · change complexAffineOrdinary b c L.symm.symm (T.ordinary.value z) =
      complexAffineOrdinary b c L.symm.symm (U.ordinary.value z)
    rw [hval]
  · intro a ha j
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · have href : T.ordinary.real_reference z.re = U.ordinary.real_reference z.re := by
        funext i
        exact Complex.ofReal_injective (hjet 0 ha i)
      change (((pullPacketTest c b L.symm T).ordinary.real_reference z.re j : ℝ) : ℂ) =
        (((pullPacketTest c b L.symm U).ordinary.real_reference z.re j : ℝ) : ℂ)
      change ((affineOrdinaryMap b c L.symm.symm (T.ordinary.real_reference z.re) j : ℝ) : ℂ) =
        ((affineOrdinaryMap b c L.symm.symm (U.ordinary.real_reference z.re) j : ℝ) : ℂ)
      rw [href]
    · rw [realJet_back_reference L T hT j hpos, realJet_back_reference L U hU j hpos]
      exact Finset.sum_congr rfl fun i _ => by rw [hjet a ha i]

/-! ### Evaluations carried by the inverse change -/

section Evaluations

variable {C : PacketCore Tag F n b} {W : PacketRequest m n k c} {T : PacketTest F n c W}

/-- An evaluation of the affine core along a new test is an evaluation of the old core along the carried test. -/
def backEvaluation (E : PacketEvaluation (affineCore b c L C) T) :
    PacketEvaluation C (pullPacketTest c b L.symm T) where
  domain := E.domain
  domain_open := E.domain_open
  raw sign α := pushLifted b c L (backTest_input L T) (E.raw sign α)
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background sign j l := pushLifted b c L (backTest_input L T) (E.background sign j l)
  logarithm sign j l := pushLifted b c L (backTest_input L T) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := by
    intro sign j l z hz
    change expandJet L.symm (E.background sign j l).jet [] z = _
    rw [expandJet_nil]
    exact E.background_identity sign j l z hz
  logarithm_identity := by
    intro sign j l z hz
    change expandJet L.symm (E.logarithm sign j l).jet [] z = _
    rw [expandJet_nil]
    exact E.logarithm_identity sign j l z hz
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α := pushLifted b c L (backTest_input L T) (E.backgroundRaw l sign α)
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := by
    intro l sign j word z hz
    change expandJet L.symm _ word z = expandJet L.symm _ word z
    exact expandJet_congr L.symm (fun w => E.background_zero_value l sign j w z hz) word
  requested_domains := E.requested_domains
  cutoffDomain := E.cutoffDomain
  cutoff r := pushLifted b c L (backTest_input L T) (E.cutoff r)

/-- The retained determinations of a seed of the affine core, carried to the old core along the carried test. -/
def backFlagEvaluation (E : PacketFlagEvaluation (affineCore b c L C) T) :
    PacketFlagEvaluation C (pullPacketTest c b L.symm T) where
  lift := E.lift
  root_lifts := E.root_lifts
  background sign j l := pushLifted b c L (backTest_input L T) (E.background sign j l)
  logarithm sign j l := pushLifted b c L (backTest_input L T) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := by
    intro sign j l z hz
    change expandJet L.symm (E.background sign j l).jet [] z = _
    rw [expandJet_nil]
    exact E.background_identity sign j l z hz
  logarithm_identity := by
    intro sign j l z hz
    change expandJet L.symm (E.logarithm sign j l).jet [] z = _
    rw [expandJet_nil]
    exact E.logarithm_identity sign j l z hz
  cutoffDomain := E.cutoffDomain
  cutoff r := pushLifted b c L (backTest_input L T) (E.cutoff r)

/-- A flag atom evaluation of the affine core along a new test, carried to the old core along the carried test. -/
def backFlagAtomEvaluation (E : PacketFlagAtomEvaluation (affineCore b c L C) T) :
    PacketFlagAtomEvaluation C (pullPacketTest c b L.symm T) :=
  { backFlagEvaluation L E.toPacketFlagEvaluation with
    backgroundRawDomain := E.backgroundRawDomain
    backgroundRawDomain_open := E.backgroundRawDomain_open
    backgroundRaw := fun l sign α => pushLifted b c L (backTest_input L T) (E.backgroundRaw l sign α)
    backgroundRaw_lift := E.backgroundRaw_lift
    terminalLift := E.terminalLift
    backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
    background_zero_prefix := E.background_zero_prefix
    background_zero_value := by
      intro l sign j word z hz
      change expandJet L.symm _ word z = expandJet L.symm _ word z
      exact expandJet_congr L.symm (fun w => E.background_zero_value l sign j w z hz) word }

end Evaluations

/-! ### Atoms and representatives -/

section Atoms

variable {C : PacketCore Tag F n b}

theorem oldAtom_back_lift {W : PacketRequest m n k c} {T : PacketTest F n c W}
    (E : PacketEvaluation (affineCore b c L C) T) (a : PacketAtom (affineCore b c L C)) :
    ((oldAtom b c L a).evaluation (backEvaluation L E)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

theorem oldAtom_back_domain {W : PacketRequest m n k c} {T : PacketTest F n c W}
    (E : PacketEvaluation (affineCore b c L C) T) (a : PacketAtom (affineCore b c L C)) :
    (oldAtom b c L a).domain (backEvaluation L E) = a.domain E := by
  cases a <;> rfl

/-- A representative of a pulled atom function along a new test is a representative of the old atom function along
the carried test. -/
def backAtomRepresentative {W : PacketRequest m n k c} {T : PacketTest F n c W}
    (E : PacketEvaluation (affineCore b c L C) T) (a : PacketAtom (affineCore b c L C))
    {x y : ComplexSpace (n + k)} (r : RepresentativeAt a.function (a.evaluation E).lift x)
    (hy : complexAffinePacketInput k b c L x = y) :
    RepresentativeAt (oldAtom b c L a).function ((oldAtom b c L a).evaluation (backEvaluation L E)).lift y := by
  cases a <;> exact oldRepresentativeAt b c L r hy

theorem germ_of_backAtomRepresentative {W W' : PacketRequest m n k c} {T : PacketTest F n c W}
    {T' : PacketTest F n c W'} (E : PacketEvaluation (affineCore b c L C) T)
    (E' : PacketEvaluation (affineCore b c L C) T') (a : PacketAtom (affineCore b c L C))
    {x x' y y' : ComplexSpace (n + k)} (hy : complexAffinePacketInput k b c L x = y)
    (hy' : complexAffinePacketInput k b c L x' = y') (r : RepresentativeAt a.function (a.evaluation E).lift x)
    (r' : RepresentativeAt a.function (a.evaluation E').lift x')
    (h : (oldAtom b c L a).function.value (backAtomRepresentative L E a r hy).representative
      =ᶠ[𝓝 y] (oldAtom b c L a).function.value (backAtomRepresentative L E' a r' hy').representative) :
    a.function.value r.representative =ᶠ[𝓝 x] a.function.value r'.representative := by
  subst hy hy'
  cases a <;> exact h.comp_tendsto ((continuous_complexAffinePacketInput b c L).tendsto x)

/-- The old flag atom of a flag atom of the affine core. -/
def unaffineFlagAtom : PacketFlagAtom (affineCore b c L C) → PacketFlagAtom C
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff r => .cutoff r

theorem unaffineFlagAtom_lift {W : PacketRequest m n k c} {T : PacketTest F n c W}
    (E : PacketFlagAtomEvaluation (affineCore b c L C) T) (a : PacketFlagAtom (affineCore b c L C)) :
    ((unaffineFlagAtom L a).evaluation (backFlagAtomEvaluation L E)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

theorem unaffineFlagAtom_domain {W : PacketRequest m n k c} {T : PacketTest F n c W}
    (E : PacketFlagAtomEvaluation (affineCore b c L C) T) (a : PacketFlagAtom (affineCore b c L C)) :
    (unaffineFlagAtom L a).domain (backFlagAtomEvaluation L E) = a.domain E := by
  cases a <;> rfl

/-- A representative of a pulled flag atom function along a new test is a representative of the old flag atom
function along the carried test. -/
def backFlagAtomRepresentative {W : PacketRequest m n k c} {T : PacketTest F n c W}
    (E : PacketFlagAtomEvaluation (affineCore b c L C) T) (a : PacketFlagAtom (affineCore b c L C))
    {x y : ComplexSpace (n + k)} (r : RepresentativeAt a.function (a.evaluation E).lift x)
    (hy : complexAffinePacketInput k b c L x = y) :
    RepresentativeAt (unaffineFlagAtom L a).function
      ((unaffineFlagAtom L a).evaluation (backFlagAtomEvaluation L E)).lift y := by
  cases a <;> exact oldRepresentativeAt b c L r hy

theorem germ_of_backFlagAtomRepresentative {W W' : PacketRequest m n k c} {T : PacketTest F n c W}
    {T' : PacketTest F n c W'} (E : PacketFlagAtomEvaluation (affineCore b c L C) T)
    (E' : PacketFlagAtomEvaluation (affineCore b c L C) T') (a : PacketFlagAtom (affineCore b c L C))
    {x x' y y' : ComplexSpace (n + k)} (hy : complexAffinePacketInput k b c L x = y)
    (hy' : complexAffinePacketInput k b c L x' = y') (r : RepresentativeAt a.function (a.evaluation E).lift x)
    (r' : RepresentativeAt a.function (a.evaluation E').lift x')
    (h : (unaffineFlagAtom L a).function.value (backFlagAtomRepresentative L E a r hy).representative
      =ᶠ[𝓝 y] (unaffineFlagAtom L a).function.value (backFlagAtomRepresentative L E' a r' hy').representative) :
    a.function.value r.representative =ᶠ[𝓝 x] a.function.value r'.representative := by
  subst hy hy'
  cases a <;> exact h.comp_tendsto ((continuous_complexAffinePacketInput b c L).tendsto x)

end Atoms

/-! ### Old plans -/

/-- A truncation of the affine tree is one of the old tree: the children are the old ones. -/
def unaffineTruncation {T : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    (Pt : PrefixTruncation (affineTree b c L T) sign j α M) : PrefixTruncation T sign j α M :=
  ⟨Pt.cutoff, Pt.deeper, Pt.terms, Pt.exact_terms⟩

/-- The old plan at the pullback, by the inverse change, of the working request of a plan of the affine core. -/
def backPlan {C : PacketCore Tag F n b} {R : PacketRequest m n k c} (Pl : PlannedPacketRequest (affineCore b c L C) R) :
    PlannedPacketRequest C (pullRequest c b L.symm Pl.working) where
  working := pullRequest c b L.symm Pl.working
  refines := PacketRequest.refines_refl _
  comparisons := []
  comparisons_clockFree e h := by simp at h
  buffer_requests _ h := h
  safe_interval := le_rfl
  collar_window := le_rfl
  truncation t ht := unaffineTruncation (c := c) L (Pl.truncation t ht)
  truncation_terms := Pl.truncation_terms
  child_use := Pl.child_use
  backgroundTruncation l sign j t ht matchAt :=
    unaffineTruncation (c := c) L (Pl.backgroundTruncation l sign j t ht matchAt)
  backgroundTruncation_terms := Pl.backgroundTruncation_terms
  background_child_use := Pl.background_child_use

/-! ### Coherence of pairs -/

section Pairs

variable {C : PacketCore Tag F n b} {order : ℕ} {R R' : PacketRequest m n k c}
  {Pl : PlannedPacketRequest (affineCore b c L C) R} {Pl' : PlannedPacketRequest (affineCore b c L C) R'}

/-- The coherence of the old plans gives that of the plans of the affine core. -/
theorem pairCoherent_affine (h : SectionLaw.PairCoherent C order (backPlan L Pl) (backPlan L Pl')) :
    SectionLaw.PairCoherent (affineCore b c L C) order Pl Pl' := by
  intro ι ι' A A' E E' _ _
  obtain ⟨H, H', hH, hH', hold⟩ := h ι ι' (pullControlled c b L.symm A) (pullControlled c b L.symm A')
    (fun i => backEvaluation L (E i)) (fun i => backEvaluation L (E' i)) (fun _ h => by cases h)
    (fun _ h => by cases h)
  refine ⟨H, H', hH, hH', fun i i' z a ho ho' hre hre' hjet hlift hz hz' hr hr' r r' => ?_⟩
  have hx := backTest_input (b := b) L (A.test i) z
  have hx' := backTest_input (b := b) L (A'.test i') z
  have hg := hold i i' z (oldAtom b c L a) ho ho' hre hre' (testsJetEquivalent_back L hre hre' hjet)
    ((congrArg C.primitiveLift (oldAtom_back_lift L (E i) a)).trans
      (hlift.trans (congrArg C.primitiveLift (oldAtom_back_lift L (E' i') a)).symm))
    ((congrArg (z ∈ ·) (oldAtom_back_domain L (E i) a)).mpr hz)
    ((congrArg (z ∈ ·) (oldAtom_back_domain L (E' i') a)).mpr hz') hr hr'
    (backAtomRepresentative L (E i) a r hx) (backAtomRepresentative L (E' i') a r' hx')
  exact germ_of_backAtomRepresentative L (E i) (E' i') a hx hx' r r' hg

/-- The flag coherence of the old plans gives that of the plans of the affine core. -/
theorem pairFlagCoherent_affine (h : SectionLaw.PairFlagCoherent C order (backPlan L Pl) (backPlan L Pl')) :
    SectionLaw.PairFlagCoherent (affineCore b c L C) order Pl Pl' := by
  intro ι ι' A A' E E' _ _
  obtain ⟨H, H', hH, hH', hold⟩ := h ι ι' (pullControlled c b L.symm A) (pullControlled c b L.symm A')
    (fun i => backFlagAtomEvaluation L (E i)) (fun i => backFlagAtomEvaluation L (E' i)) (fun _ h => by cases h)
    (fun _ h => by cases h)
  refine ⟨H, H', hH, hH', fun i i' z a ho ho' hre hre' hjet hlift hz hz' hr hr' r r' => ?_⟩
  have hx := backTest_input (b := b) L (A.test i) z
  have hx' := backTest_input (b := b) L (A'.test i') z
  have hg := hold i i' z (unaffineFlagAtom L a) ho ho' hre hre' (testsJetEquivalent_back L hre hre' hjet)
    ((congrArg C.primitiveLift (unaffineFlagAtom_lift L (E i) a)).trans
      (hlift.trans (congrArg C.primitiveLift (unaffineFlagAtom_lift L (E' i') a)).symm))
    ((congrArg (z ∈ ·) (unaffineFlagAtom_domain L (E i) a)).mpr hz)
    ((congrArg (z ∈ ·) (unaffineFlagAtom_domain L (E' i') a)).mpr hz') hr hr'
    (backFlagAtomRepresentative L (E i) a r hx) (backFlagAtomRepresentative L (E' i') a r' hx')
  exact germ_of_backFlagAtomRepresentative L (E i) (E' i') a hx hx' r r' hg

end Pairs

/-! ### Coherence -/

/-- The coherence of a core at one order, for every plan, gives that of its affine change at the same order, for
every plan. -/
theorem coherence_affine {C : PacketCore Tag F n b} {order : ℕ}
    (hK : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R, PacketCoherence C order plan) :
    ∀ plan : ∀ R : PacketRequest m n k c, PlannedPacketRequest (affineCore b c L C) R,
      PacketCoherence (affineCore b c L C) order plan := by
  classical
  intro plan
  have pair : ∀ R R' : PacketRequest m n k c,
      SectionLaw.PairCoherent (affineCore b c L C) order (plan R) (plan R') ∧
        SectionLaw.PairFlagCoherent (affineCore b c L C) order (plan R) (plan R') := by
    intro R R'
    let X := pullRequest c b L.symm (plan R).working
    let X' := pullRequest c b L.symm (plan R').working
    let base : ∀ Y : PacketRequest m n k b, PlannedPacketRequest C Y := fun Y => (initialSourcePlan C Y).choose
    let old : ∀ Y : PacketRequest m n k b, PlannedPacketRequest C Y := fun Y =>
      if h1 : Y = X then h1 ▸ backPlan L (plan R) else if h2 : Y = X' then h2 ▸ backPlan L (plan R') else base Y
    have e1 : old X = backPlan L (plan R) := by
      simp only [old, dif_pos]
    have hold : SectionLaw.PairCoherent C order (backPlan L (plan R)) (backPlan L (plan R')) ∧
        SectionLaw.PairFlagCoherent C order (backPlan L (plan R)) (backPlan L (plan R')) := by
      by_cases hXX : X' = X
      · exact PassiveLaw.pairCoherent_congr (P₁ := backPlan L (plan R)) (P₂ := backPlan L (plan R')) hXX.symm rfl
          (SectionLaw.pairCoherent_of_eq (hK old) e1 e1)
      · have e2 : old X' = backPlan L (plan R') := by
          simp only [old, dif_neg hXX, dif_pos]
        exact SectionLaw.pairCoherent_of_eq (hK old) e1 e2
    exact ⟨pairCoherent_affine L hold.1, pairFlagCoherent_affine L hold.2⟩
  exact ⟨fun R R' => (pair R R').1, fun R R' => (pair R R').2⟩

#print axioms backEvaluation
#print axioms backFlagAtomEvaluation
#print axioms backPlan
#print axioms pairCoherent_affine
#print axioms pairFlagCoherent_affine
#print axioms coherence_affine

end Hilbert16.CleanRoom.AffineListed
