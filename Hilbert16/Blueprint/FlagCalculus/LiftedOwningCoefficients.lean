import Hilbert16.Blueprint.FlagCalculus.RawCoefficientGerms
import Hilbert16.Blueprint.FlagCalculus.AmbientUnits.ContDiffOnOwningPolynomial
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
/-!
# Lifted actual implicit coefficient functions

All sufficiently deep actual finite rooms represent a single smooth
lifted coefficient. The independent unknown state is retained, and
agreement on overlaps follows from the original raw determinations.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

namespace OwningCoefficientRoom

variable {sign : Bool} {band : Fin m} {a : ℝ}

end OwningCoefficientRoom

section Independent

variable {s : Bool} {j : Fin m} {a : ℝ}

/-- The degree-one zero-child tensor as a matrix acting on the unknown.
Source: `04-calculus.tex:1018–1026`. -/
def owningLinearTerm (A : OwningTaylorAtom q → ℂ) (v : ComplexSpace q) : ComplexSpace q :=
  fun i => ∑ color : Fin 1 → Fin q, A (.tensor 0 1 color i) * ∏ t, v (color t)

/-- The inverse entries act in the same coordinates.
Source: `04-calculus.tex:1037–1047`. -/
def owningInverseTerm (A : OwningTaylorAtom q → ℂ) (v : ComplexSpace q) : ComplexSpace q :=
  fun i => ∑ l, A (.inverse i l) * v l

/-- On one open set take the actual zero child and all positive children
below the requested exponent. Their ordinary derivatives determine the
Taylor tensors. The inverse entries invert the actual linear term.
Source: `04-calculus.tex:95–109,1018–1048,1080–1087`. -/
structure OwningCoefficientWindow (P : OrdinaryImplicitProblem Tag F n q b root)
    (s : Bool) (j : Fin m) (a : ℝ) where
  /-- The retained determination of all entries. Source: `04-calculus.tex:95–100,223–241`. -/
  lift : Tag
  /-- The common independent input set. Source: `04-calculus.tex:95–109,1018–1048`. -/
  room : Set (ComplexSpace (n + k) × ComplexSpace q)
  /-- Use local representatives on an open set. Source: `04-calculus.tex:95–100`. -/
  opened : IsOpen room
  /-- The old child functions before substitution. Source: `04-calculus.tex:1006–1029`. -/
  child : ℝ → (ComplexSpace (n + k) × ComplexSpace q) → ComplexSpace q
  /-- Keep the actual zero child and each original positive seed up to the requested exponent. Source: `04-calculus.tex:1018–1048`. -/
  actual : ∀ v, (v = 0 ∨ v ∈ fullOwningSeedValues P s j ∧ v ≤ a) →
    ∀ z ∈ room, ∀ i, ∃ r : RepresentativeAt ((P.equation i).raw s (PacketLabel.child j 0 v))
      lift (ordinaryGraphInput z.1 z.2), child v z i = r.value
  /-- The tensor coordinates and inverse entries. Source: `04-calculus.tex:1018–1048`. -/
  atom : OwningTaylorAtom q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ
  /-- These are the independent derivatives with their Taylor factorials. Only the ordinary constant is omitted. Source: `04-calculus.tex:1010–1027`. -/
  tensor : ∀ v h color i z, z ∈ room →
    atom (.tensor v h color i) z = if v = 0 ∧ h = 0 then 0 else
      (1 / (h.factorial : ℂ)) * unknownWirtingerJet (List.ofFn color)
        (fun u => child v (z.1, u) i) z.2
  /-- Both inverse identities are pointwise at the independent input. Source: `04-calculus.tex:1037–1047`. -/
  inverse : ∀ z ∈ room,
    Function.LeftInverse (owningInverseTerm (fun t => atom t z)) (owningLinearTerm (fun t => atom t z)) ∧
    Function.RightInverse (owningInverseTerm (fun t => atom t z)) (owningLinearTerm (fun t => atom t z))
  /-- Retain the differentiated finite factors on the room. Source: `04-calculus.tex:95–109,1080–1087`. -/
  smooth : ∀ t, ContDiffOn ℝ (⊤ : ℕ∞) (atom t) room

namespace OwningCoefficientWindow

variable (R T : OwningCoefficientWindow P s j a)

/-- Actual tensor entries agree on a common determination before solving
any equation, even when the underlying finite lists differ.
Source: `04-calculus.tex:95–109,223–241,1018–1048`. -/
theorem tensor_eq (hl : R.lift = T.lift) (v : ℝ)
    (hv : v = 0 ∨ v ∈ fullOwningSeedValues P s j ∧ v ≤ a)
    (h : ℕ) (color : Fin h → Fin q) (i : Fin q)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ R.room ∩ T.room) :
    R.atom (.tensor v h color i) z = T.atom (.tensor v h color i) z := by
  have opened : IsOpen {u : ComplexSpace q | (z.1, u) ∈ R.room ∩ T.room} :=
    (R.opened.inter T.opened).preimage (continuous_const.prodMk continuous_id)
  have heq : (fun u => R.child v (z.1, u) i) =ᶠ[nhds z.2] fun u => T.child v (z.1, u) i := by
    filter_upwards [opened.mem_nhds hz] with u hu
    obtain ⟨r, hr⟩ := R.actual v hv _ hu.1 i
    obtain ⟨t, ht⟩ := T.actual v hv _ hu.2 i
    exact hr.trans ((((P.equation i).raw s (PacketLabel.child j 0 v)).overlap
      r.representative t.representative (r.same_lift.trans (hl.trans t.same_lift.symm))
      ⟨r.contains, t.contains⟩).trans ht.symm)
  rw [R.tensor _ _ _ _ _ hz.1, T.tensor _ _ _ _ _ hz.2,
    (unknownWirtingerJet_eventuallyEq heq (List.ofFn color)).self_of_nhds]

/-- Matrix inversion is unique at each independent point of the overlap.
Source: `04-calculus.tex:1037–1047`. -/
theorem inverse_eq (hl : R.lift = T.lift) (i l : Fin q)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ R.room ∩ T.room) :
    R.atom (.inverse i l) z = T.atom (.inverse i l) z := by
  have eq : owningLinearTerm (fun t => R.atom t z) = owningLinearTerm (fun t => T.atom t z) := by
    funext v r
    unfold owningLinearTerm
    exact Finset.sum_congr rfl fun c _ => congrArg (· * _) (R.tensor_eq T hl 0 (.inl rfl) 1 c r z hz)
  have inv : owningInverseTerm (fun t => R.atom t z) = owningInverseTerm (fun t => T.atom t z) := by
    funext v
    apply (R.inverse z hz.1).1.injective
    rw [(R.inverse z hz.1).2 v, eq, (T.inverse z hz.2).2 v]
  have entry := congrFun (congrFun inv (Pi.single l 1)) i
  simpa [owningInverseTerm, Pi.single_apply] using entry

/-- Evaluate exactly the finite polynomial of the original full seed set.
Source: `04-calculus.tex:1037–1048,1091–1105`. -/
def value (i : Fin q) (z : ComplexSpace (n + k) × ComplexSpace q) :=
  MvPolynomial.eval (fun t => R.atom t z)
    (owningCoefficientPolynomial (fullOwningSeeds P s j) (owningExponent a) i)

/-- The finite formula is intrinsic on overlaps of its old determinations.
Source: `04-calculus.tex:95–109,223–241,1037–1048`. -/
theorem value_eq (hl : R.lift = T.lift) (i : Fin q) :
    EqOn (R.value i) (T.value i) (R.room ∩ T.room) := by
  intro z hz
  let poly := owningCoefficientPolynomial (fullOwningSeeds P s j) (owningExponent a) i
  have atoms (t) (ht : t ∈ poly.vars) : R.atom t z = T.atom t z := by
    have allowed := owningCoefficientPolynomial_allowed (fullOwningSeeds P s j)
      (owningExponent a) i t ht
    cases t with
    | inverse l k => exact R.inverse_eq T hl l k z hz
    | tensor v h color row =>
      refine R.tensor_eq T hl v ?_ h color row z hz
      rcases allowed with ⟨hv, le⟩
      rcases Set.mem_insert_iff.mp hv with e | pos
      · exact Or.inl (congrArg Prod.fst (congrArg ofLex e))
      exact Or.inr ⟨(fullOwningSeeds_mem P s j (owningExponent v)).mp pos,
        Prod.Lex.monotone_fst (owningExponent v) (owningExponent a) le⟩
  change MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun atom => R.atom atom z) poly =
    MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun atom => T.atom atom z) poly
  exact MvPolynomial.eval₂Hom_congr' rfl (fun t ht _ => atoms t ht) rfl

end OwningCoefficientWindow

end Independent

/-- The coefficient function on independent regular windows.
Source: `04-calculus.tex:95–109,1018–1048,1068–1087`. -/
def liftedOwningCoefficient (P : OrdinaryImplicitProblem Tag F n q b root)
    (sign : Bool) (band : Fin m) (a : ℝ) (i : Fin q) : LiftedFunction Tag ((n + q) + k) where
  Representative := OwningCoefficientWindow P sign band a
  tag := OwningCoefficientWindow.lift
  domain := fun R => (ordinaryGraphEquiv n k q).symm ⁻¹' R.room
  domain_open := fun R => R.opened.preimage (ordinaryGraphEquiv n k q).symm.continuous
  value := fun R z => R.value i (ordinaryGraphPair z)
  smooth := fun R => (contDiffOn_owningPolynomial R.room R.atom R.smooth
    (owningCoefficientPolynomial (fullOwningSeeds P sign band) (owningExponent a) i)).comp_continuousLinearMap
      ((ordinaryGraphEquiv n k q).symm.toContinuousLinearMap.restrictScalars ℝ)
  overlap := fun R T hl _ hz => R.value_eq T hl i hz

end Hilbert16.Blueprint
