import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Leading coefficient and real-locus separation conclusions

The statements concern actual real targets in an open ordinary neighborhood.
They do not infer vanishing from a coefficient's value at the germ point, and
they do not assume convergence of the full exponential tree.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A nonzero paired array has a first nonzero leaf.
Source: 03-separation.tex:214–220. -/
theorem first_paired_coefficient {m n : ℕ} {b : Space n} (A : PairedArray m n b)
    (hA : ¬ A.IsZero) :
    ∃ ν : Retest.FlagExponent m, (∃ sign, (A sign).coeff ν ≠ 0) ∧
      ∀ sign μ, μ < ν → (A sign).coeff μ = 0 := by
  classical
  let U : Set (Retest.FlagExponent m) :=
    Function.support (A true).coeff ∪ Function.support (A false).coeff
  have hU : U.IsPWO :=
    ((A true).prefixLeftFinite.union (A false).prefixLeftFinite).isPWO
  have hne : U.Nonempty := by
    change ¬ (∀ sign ν, (A sign).coeff ν = 0) at hA
    push_neg at hA
    obtain ⟨sign, ν, hν⟩ := hA
    refine ⟨ν, ?_⟩
    cases sign with
    | false => exact Or.inr hν
    | true => exact Or.inl hν
  obtain ⟨ν, hν⟩ := hU.exists_minimal hne
  refine ⟨ν, ?_, ?_⟩
  · rcases hν.1 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · intro sign μ hμ
    by_contra hcoeff
    have hm : μ ∈ U := by
      cases sign with
      | false => exact Or.inr hcoeff
      | true => exact Or.inl hcoeff
    exact (not_lt_of_ge (hν.2 hm hμ.le)) hμ

namespace PacketTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

def actualValue (T : PacketTargets C R) (q : ℕ) : ℂ := (T.central q).value

def normalizedValue (T : PacketTargets C R) (ν : Retest.FlagExponent m) (q : ℕ) : ℂ :=
  Complex.exp (∑ j, (exponentCoordinates m ν j : ℂ) * Complex.exp (T.logarithm q j).value) *
    T.actualValue q

def coefficientValue (T : PacketTargets C R) (ν : Retest.FlagExponent m) (q : ℕ) : ℂ :=
  (C.coefficient true (exponentCoordinates m ν)).value
    (fun j => (T.point q (Fin.castAdd k j) : ℂ))

end PacketTargets

/-- Equality of the first nonzero lateral germs and local uniform leading
limits, formulated by arbitrary target sequences in smaller ordinary rooms.
Source: 03-separation.tex:222–253,1118–1218. -/
def LeadingSeparation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) : Prop :=
  ∃ ν : Retest.FlagExponent m,
    (∃ sign, (C.tree.array sign).coeff ν ≠ 0) ∧
    (∀ sign μ, μ < ν → (C.tree.array sign).coeff μ = 0) ∧
    (C.tree.array true).coeff ν = (C.tree.array false).coeff ν ∧
    ∀ R : PacketRequest m n k b,
      ∃ R' : PacketRequest m n k b, R.Refines R' ∧
        R'.ordinary.smaller ⊆ (C.coefficient true (exponentCoordinates m ν)).domain ∧
        ∀ T : PacketTargets C R',
          Tendsto (fun q => T.normalizedValue ν q - T.coefficientValue ν q) atTop (𝓝 0)

/-- Zero terminal data imply exact eventual zero on every actual real target
sequence, after a local ordinary shrinking. Source: 03-separation.tex:222–227. -/
def ZeroSeparation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) : Prop :=
  ∀ R : PacketRequest m n k b, ∃ R' : PacketRequest m n k b, R.Refines R' ∧
    ∀ T : PacketTargets C R', ∀ᶠ q in atTop, T.actualValue q = 0

/-- Separation includes both the exact-zero and the first-germ alternatives. -/
def PacketSeparationTheorem : Prop :=
  ∀ (Tag : Type) (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (C : PacketCore Tag F n b), PacketData C →
      (C.tree.array.IsZero → ZeroSeparation C) ∧
      (¬ C.tree.array.IsZero → LeadingSeparation C)

end Hilbert16.Blueprint
