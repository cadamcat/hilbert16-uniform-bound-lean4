import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # Finite Taylor words of reachable positive raw prefixes -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

private def pathSupport {d : ℕ}
    (children : (j : Fin d) → Space j.val → Set ℝ) : Set (Retest.FlagExponent d) :=
  {ν | ∀ j, exponentCoordinates d ν j ∈
    children j (PacketLabel.takePrefix (exponentCoordinates d ν) j)}

private theorem takePrefix_cons {d : ℕ} (a : ℝ) (ν : Space d) (j : Fin d) :
    PacketLabel.takePrefix (Fin.cons a ν) j.succ =
      Fin.cons a (PacketLabel.takePrefix ν j) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

private theorem pathSupport_prefix {d : ℕ}
    (children : (j : Fin d) → Space j.val → Set ℝ)
    (hchildren : ∀ j α M, (children j α ∩ Iic M).Finite) :
    Retest.PrefixLeftFinite (pathSupport children) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    constructor
    · intro M
      apply (hchildren ⟨0, Nat.zero_lt_succ d⟩ Fin.elim0 M).subset
      rintro a ⟨⟨ν, hν, rfl⟩, hM⟩
      refine ⟨?_, hM⟩
      have he : PacketLabel.takePrefix (exponentCoordinates (d + 1) ν)
          ⟨0, Nat.zero_lt_succ d⟩ = Fin.elim0 := funext fun i => Fin.elim0 i
      have h0 := hν ⟨0, Nat.zero_lt_succ d⟩
      rw [he] at h0
      exact h0
    · intro a
      apply (ih (fun j α => children j.succ (Fin.cons a α))
        (fun j α M => hchildren j.succ (Fin.cons a α) M)).mono
      intro ν hν j
      have h := hν j.succ
      change exponentCoordinates d ν j ∈ children j.succ
        (PacketLabel.takePrefix (Fin.cons a (exponentCoordinates d ν)) j.succ) at h
      rw [takePrefix_cons] at h
      exact h

/-- Reachability through the original raw child sets is prefix-left-finite.
No test on terminal coefficient germs discards a raw branch. -/
theorem reachableRawPrefix_prefix {m n d : ℕ} {b : Space n}
    (T : PacketTree m n b) (sign : Bool) (hd : d ≤ m) :
    Retest.PrefixLeftFinite
      {ν : Retest.FlagExponent d | reachableRawPrefix T sign hd (exponentCoordinates d ν)} :=
  pathSupport_prefix
    (fun j α => T.children sign ⟨j.val, lt_of_lt_of_le j.isLt hd⟩ α)
    (fun j α M => T.children_left_finite sign ⟨j.val, lt_of_lt_of_le j.isLt hd⟩ α M)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Strict-positive reachable prefixes from the actual input raw trees.
Zero increments are excluded before forming Taylor words. -/
def rawPositivePrefixSupport (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) : Set (Retest.FlagExponent d.val) :=
  {ν | 0 < ν ∧ ∃ i, reachableRawPrefix (A.core i).tree sign
    (Nat.le_of_lt_succ d.isLt) (exponentCoordinates d.val ν)}

/-- Finite unions of the actual reachable supports preserve the successive
fixed-prefix finiteness needed for Taylor extraction. -/
theorem rawPositivePrefixSupport_prefix (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) : Retest.PrefixLeftFinite (rawPositivePrefixSupport A sign d) := by
  have h := Retest.PrefixLeftFinite.biUnion (s := (Set.univ : Set (Fin s)))
    Set.finite_univ (fun i _ => reachableRawPrefix_prefix (A.core i).tree sign
      (Nat.le_of_lt_succ d.isLt))
  apply h.mono
  rintro ν ⟨_, i, hi⟩
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨mem_univ i, hi⟩⟩

/-- The exact finite ordered word fiber at one actual output prefix. -/
def rawPrefixCoefficientWords (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) :
    Finset (List (Retest.FlagExponent d.val)) :=
  (Retest.finite_coefficientWords (rawPositivePrefixSupport_prefix A sign d).isPWO
    (fun _ h => h.1) (exponentOfCoordinates d.val μ)).toFinset

/-- Membership records both the actual reachable strict-positive factors
and their exact sum, without bounding a lexicographic initial segment. -/
theorem mem_rawPrefixCoefficientWords (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (word : List (Retest.FlagExponent d.val)) :
    word ∈ rawPrefixCoefficientWords A sign d μ ↔
      (∀ ν ∈ word, ν ∈ rawPositivePrefixSupport A sign d) ∧
        word.sum = exponentOfCoordinates d.val μ := by
  classical
  exact Set.Finite.mem_toFinset _

/-- A coloring uses a letter only when it is reachable in that particular
input's raw tree. Unreachable labels are not substituted as factors. -/
def rawPrefixColorings (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) (word : List (Retest.FlagExponent d.val)) :
    Finset (Fin word.length → Fin s) := by
  classical
  exact Finset.univ.filter fun color => ∀ q,
    reachableRawPrefix (A.core (color q)).tree sign (Nat.le_of_lt_succ d.isLt)
      (exponentCoordinates d.val (word.get q))

/-- The finite index for actual colored Taylor terms records reachability
of every factor in its own original raw tree. -/
abbrev RawPrefixTaylorIndex (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) :=
  Σ word : ↥(rawPrefixCoefficientWords A sign d μ),
    ↥(rawPrefixColorings A sign d word.val)

end Hilbert16.AnalyticOperations
