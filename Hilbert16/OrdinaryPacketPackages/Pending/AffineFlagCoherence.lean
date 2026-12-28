import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
/-! # Coherence of the flag atoms under an affine ordinary change -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n) {C : PacketCore Tag F n b}

/-! ### Real jets of carried tests -/

private theorem realJet_push_reference {W : PacketRequest m n k b}
    (T : PacketTest F n c (pullRequest b c L W)) {u : ℝ} (hu : (u : ℂ) ∈ T.ordinary.domain)
    (j : Fin n) {a : ℕ} (ha : 0 < a) :
    realJet a (fun v => ((pushPacketTest b c L T).ordinary.real_reference v j : ℂ)) u =
      ∑ i, ((L.symm.symm.toContinuousLinearMap (Pi.single i 1) j : ℝ) : ℂ) *
        realJet a (fun v => (T.ordinary.real_reference v i : ℂ)) u :=
  realJet_affine_image (testRealDomain_open T.ordinary) hu (testReference_smooth T.ordinary)
    (b - L.symm.symm c) L.symm.symm.toContinuousLinearMap j ha

/-- Finite-jet equivalence of new tests at a real point of both ordinary
domains gives finite-jet equivalence of the carried tests. -/
private theorem testsJetEquivalent_push {W W' : PacketRequest m n k b}
    {T : PacketTest F n c (pullRequest b c L W)} {U : PacketTest F n c (pullRequest b c L W')}
    {r : ℕ} {z : ℂ} (hT : (z.re : ℂ) ∈ T.ordinary.domain) (hU : (z.re : ℂ) ∈ U.ordinary.domain)
    (h : TestsJetEquivalent r T U z) :
    TestsJetEquivalent r (pushPacketTest b c L T) (pushPacketTest b c L U) z := by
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
      change (((pushPacketTest b c L T).ordinary.real_reference z.re j : ℝ) : ℂ) =
        (((pushPacketTest b c L U).ordinary.real_reference z.re j : ℝ) : ℂ)
      change ((affineOrdinaryMap b c L.symm.symm (T.ordinary.real_reference z.re) j : ℝ) : ℂ) =
        ((affineOrdinaryMap b c L.symm.symm (U.ordinary.real_reference z.re) j : ℝ) : ℂ)
      rw [href]
    · rw [realJet_push_reference b c L T hT j hpos, realJet_push_reference b c L U hU j hpos]
      exact Finset.sum_congr rfl fun i _ => by rw [hjet a ha i]

/-! ### Flag atom evaluations and representatives -/

private def pushFlagAtomEvaluation {W : PacketRequest m n k b}
    {T : PacketTest F n c (pullRequest b c L W)}
    (E : PacketFlagAtomEvaluation (affineCore b c L C) T) :
    PacketFlagAtomEvaluation C (pushPacketTest b c L T) :=
  { pushFlagEvaluation b c L E.toPacketFlagEvaluation with
    backgroundRawDomain := E.backgroundRawDomain
    backgroundRawDomain_open := E.backgroundRawDomain_open
    backgroundRaw := fun l sign α =>
      pushLifted b c L (pushPacketTest_input b c L T) (E.backgroundRaw l sign α)
    backgroundRaw_lift := E.backgroundRaw_lift
    terminalLift := E.terminalLift
    backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
    background_zero_prefix := E.background_zero_prefix
    background_zero_value := by
      intro l sign j word z hz
      change expandJet L.symm _ word z = expandJet L.symm _ word z
      exact expandJet_congr L.symm (fun w => E.background_zero_value l sign j w z hz) word }

private def oldFlagAtom : PacketFlagAtom (affineCore b c L C) → PacketFlagAtom C
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff r => .cutoff r

private theorem oldFlagAtom_push_lift {W : PacketRequest m n k b}
    {T : PacketTest F n c (pullRequest b c L W)}
    (E : PacketFlagAtomEvaluation (affineCore b c L C) T) (a : PacketFlagAtom (affineCore b c L C)) :
    ((oldFlagAtom b c L a).evaluation (pushFlagAtomEvaluation b c L E)).lift = (a.evaluation E).lift := by
  cases a <;> rfl

private theorem oldFlagAtom_push_domain {W : PacketRequest m n k b}
    {T : PacketTest F n c (pullRequest b c L W)}
    (E : PacketFlagAtomEvaluation (affineCore b c L C) T) (a : PacketFlagAtom (affineCore b c L C)) :
    (oldFlagAtom b c L a).domain (pushFlagAtomEvaluation b c L E) = a.domain E := by
  cases a <;> rfl

private def oldRepresentativeAt {f : LiftedFunction Tag (n + k)} {lift : Tag} {x y : ComplexSpace (n + k)}
    (r : RepresentativeAt (affinePull b c L f) lift x) (hy : complexAffinePacketInput k b c L x = y) :
    RepresentativeAt f lift y where
  representative := r.representative
  contains := hy ▸ r.contains
  same_lift := r.same_lift

private theorem continuous_complexAffinePacketInput :
    Continuous (complexAffinePacketInput k b c L) :=
  (complexAffinePacketInput_smooth b c L).continuous

private def oldFlagAtomRepresentative {W : PacketRequest m n k b}
    {T : PacketTest F n c (pullRequest b c L W)}
    (E : PacketFlagAtomEvaluation (affineCore b c L C) T) (a : PacketFlagAtom (affineCore b c L C))
    {x y : ComplexSpace (n + k)} (r : RepresentativeAt a.function (a.evaluation E).lift x)
    (hy : complexAffinePacketInput k b c L x = y) :
    RepresentativeAt (oldFlagAtom b c L a).function
      ((oldFlagAtom b c L a).evaluation (pushFlagAtomEvaluation b c L E)).lift y := by
  cases a <;> exact oldRepresentativeAt b c L r hy

private theorem germ_of_oldFlagAtomRepresentative {W W' : PacketRequest m n k b}
    {T : PacketTest F n c (pullRequest b c L W)} {T' : PacketTest F n c (pullRequest b c L W')}
    (E : PacketFlagAtomEvaluation (affineCore b c L C) T)
    (E' : PacketFlagAtomEvaluation (affineCore b c L C) T')
    (a : PacketFlagAtom (affineCore b c L C)) {x x' y y' : ComplexSpace (n + k)}
    (hy : complexAffinePacketInput k b c L x = y) (hy' : complexAffinePacketInput k b c L x' = y')
    (r : RepresentativeAt a.function (a.evaluation E).lift x)
    (r' : RepresentativeAt a.function (a.evaluation E').lift x')
    (h : (oldFlagAtom b c L a).function.value (oldFlagAtomRepresentative b c L E a r hy).representative
      =ᶠ[𝓝 y] (oldFlagAtom b c L a).function.value
        (oldFlagAtomRepresentative b c L E' a r' hy').representative) :
    a.function.value r.representative =ᶠ[𝓝 x] a.function.value r'.representative := by
  subst hy hy'
  cases a <;> exact h.comp_tendsto ((continuous_complexAffinePacketInput b c L).tendsto x)

/- Proof sketch. The argument of `pullCoherence.identifies` (Affine/Coherence.lean), on flag atom
evaluations. Push each flag atom evaluation of the transported core to the old core on
`pushPacketTest`: its flag fields as in `pushFlagEvaluation` (Affine/Responses.lean), its
background raw fields as in `pushEvaluation` (Affine/Push.lean). Map a flag atom to the same old
flag atom (the four non-raw cases of `oldAtom`). Copy `testsJetEquivalent_push` and the lift,
domain, representative and germ lemmas of Affine/Coherence.lean for flag atoms (each by
`cases a <;> …` as there), apply `H.identifies_flag` at `pushRequest b c L R`,
`pushRequest b c L R'` with `pushControlled`, and pull the germ identity back along the
continuous affine change of inputs. The thresholds are those of `H.identifies_flag`. -/
/-- Coherence of the flag atoms of the transported core with the carried plans.
Source: 04-calculus.tex:223–231,662–673. -/
theorem pullCoherence_identifies_flag {order : ℕ}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (H : PacketCoherence C order plan) :
    PacketFlagCoherence (affineCore b c L C) order (pullPlans b c L plan) := by
  intro R R' ι ι' A A' E E' hA hA'
  obtain ⟨H₀, H₀', hH, hH', hid⟩ := H.identifies_flag (pushRequest b c L R) (pushRequest b c L R')
    ι ι' (pushControlled b c L A) (pushControlled b c L A')
    (fun i => pushFlagAtomEvaluation b c L (E i)) (fun i => pushFlagAtomEvaluation b c L (E' i)) hA hA'
  refine ⟨H₀, H₀', hH, hH', ?_⟩
  intro i i' z a ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  have hx := pushPacketTest_input b c L (A.test i) z
  have hx' := pushPacketTest_input b c L (A'.test i') z
  have hold := hid i i' z (oldFlagAtom b c L a) ho ho' hre hre'
    (testsJetEquivalent_push b c L hre hre' hjet)
    ((congrArg C.primitiveLift (oldFlagAtom_push_lift b c L (E i) a)).trans
      (hlift.trans (congrArg C.primitiveLift (oldFlagAtom_push_lift b c L (E' i') a)).symm))
    ((congrArg (z ∈ ·) (oldFlagAtom_push_domain b c L (E i) a)).mpr hz)
    ((congrArg (z ∈ ·) (oldFlagAtom_push_domain b c L (E' i') a)).mpr hz') hr hr'
    (oldFlagAtomRepresentative b c L (E i) a r hx) (oldFlagAtomRepresentative b c L (E' i') a r' hx')
  exact germ_of_oldFlagAtomRepresentative b c L (E i) (E' i') a hx hx' r r' hold

end Hilbert16.OrdinaryPacketPackages
