import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Product trees retaining complete raw prefixes

The child set of a product is built from all pairs of reachable raw prefixes.
It retains possible zero branches independently of formal convolution and
has finite child sections at every output prefix.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set
open scoped Pointwise

variable {m n : ℕ} {b : Space n}

theorem rawChildSum_left_finite {A B : Set ℝ}
    (hA : ∀ M, (A ∩ Iic M).Finite) (hB : ∀ M, (B ∩ Iic M).Finite) (M : ℝ) :
    ((A + B) ∩ Iic M).Finite := by
  apply ((finite_rawChildPairs_below hA hB M).image (fun p => p.1 + p.2)).subset
  rintro x ⟨⟨a, ha, c, hc, rfl⟩, hx⟩
  exact ⟨(a, c), ⟨ha, hc, hx⟩, rfl⟩

/-- The next product children use every reachable input prefix pair,
including pairs whose complete terminal contribution vanishes.
Source: 04-calculus.tex:245–268,280–313. -/
def rawProductChildren (T U : PacketTree m n b) (sign : Bool)
    (j : Fin m) (μ : Space j.val) : Set ℝ :=
  ⋃ p ∈ rawPrefixProductFiber T U sign (Nat.le_of_lt j.isLt) μ,
    T.children sign j p.1 + U.children sign j p.2

theorem rawProductChildren_left_finite (T U : PacketTree m n b) (sign : Bool)
    (j : Fin m) (μ : Space j.val) (M : ℝ) :
    (rawProductChildren T U sign j μ ∩ Iic M).Finite := by
  have hfin := (finite_rawPrefixProductFiber T U sign (Nat.le_of_lt j.isLt) μ).biUnion
    (fun p _ => rawChildSum_left_finite (T.children_left_finite sign j p.1)
      (U.children_left_finite sign j p.2) M)
  apply hfin.subset
  rintro x ⟨hx, hM⟩
  obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_biUnion hp ⟨hx, hM⟩

/-- A reachable pair at the extended prefix contributes its last
coordinate sum to the exact product child set. -/
theorem rawProductChild_of_prefixFiber (T U : PacketTree m n b) (sign : Bool)
    (j : Fin m) (α : Space j.val) (a : ℝ)
    {p : Space (j.val + 1) × Space (j.val + 1)}
    (hp : p ∈ rawPrefixProductFiber T U sign (by omega) (Fin.snoc α a)) :
    a ∈ rawProductChildren T U sign j α := by
  have hinit : Fin.init p.1 + Fin.init p.2 = α := by
    funext i
    have h := congrFun hp.2.2 i.castSucc
    simpa only [Pi.add_apply, Fin.snoc_castSucc, Fin.init] using h
  have hlast : p.1 (Fin.last j.val) + p.2 (Fin.last j.val) = a := by
    have h := congrFun hp.2.2 (Fin.last j.val)
    simpa only [Pi.add_apply, Fin.snoc_last] using h
  apply Set.mem_iUnion₂.mpr
  refine ⟨(Fin.init p.1, Fin.init p.2),
    ⟨reachableRawPrefix_init T sign hp.1, reachableRawPrefix_init U sign hp.2.1, hinit⟩, ?_⟩
  exact ⟨_, reachableRawPrefix_last T sign hp.1,
    _, reachableRawPrefix_last U sign hp.2.1, hlast⟩

/-- A nonzero leaf must traverse all its original raw child sets. The
converse is deliberately unnecessary: raw zero subtrees remain present. -/
theorem nonzero_leaf_reachable (T : PacketTree m n b) (sign : Bool)
    (ν : Retest.FlagExponent m) (hν : (T.array sign).coeff ν ≠ 0) :
    reachableRawPrefix T sign le_rfl (exponentCoordinates m ν) := by
  intro i
  by_contra hi
  have hz := T.absent_leaf sign (exponentCoordinates m ν) i hi
  exact hν (by simpa only [exponentOfCoordinates_coordinates] using hz)

theorem reachableRawPrefix_take (T : PacketTree m n b) (sign : Bool)
    {ν : Space m} (hν : reachableRawPrefix T sign le_rfl ν) (j : Fin m) :
    reachableRawPrefix T sign (Nat.le_of_lt j.isLt) (PacketLabel.takePrefix ν j) := by
  intro i
  exact hν ⟨i.val, lt_trans i.isLt j.isLt⟩

/-- An actual pair of reachable leaves gives every required product
child, whether or not either terminal coefficient is nonzero. -/
theorem rawProductChildren_of_reachable (T U : PacketTree m n b) (sign : Bool)
    {α β : Space m} (hα : reachableRawPrefix T sign le_rfl α)
    (hβ : reachableRawPrefix U sign le_rfl β) (j : Fin m) :
    α j + β j ∈ rawProductChildren T U sign j (PacketLabel.takePrefix (α + β) j) := by
  apply Set.mem_iUnion₂.mpr
  refine ⟨(PacketLabel.takePrefix α j, PacketLabel.takePrefix β j),
    ⟨reachableRawPrefix_take T sign hα j, reachableRawPrefix_take U sign hβ j, rfl⟩, ?_⟩
  exact ⟨α j, hα j, β j, hβ j, rfl⟩

/-- The formal array is the exact finite convolution, while raw child
sets retain the larger reachable tree.
Source: 04-calculus.tex:245–268,280–313. -/
def rawProductTree (T U : PacketTree m n b) : PacketTree m n b where
  children := rawProductChildren T U
  children_left_finite := rawProductChildren_left_finite T U
  array := fun sign => T.array sign * U.array sign
  absent_leaf := by
    intro sign ν j habsent
    by_contra hν
    obtain ⟨α, hα, β, hβ, hsum⟩ :=
      Retest.CoefficientArray.support_mul_subset (T.array sign) (U.array sign) hν
    have hcoords : exponentCoordinates m α + exponentCoordinates m β = ν := by
      funext i
      have h := congrFun (congrArg (exponentCoordinates m) hsum) i
      simpa only [coordinates_add, exponentCoordinates_ofCoordinates, Pi.add_apply] using h
    have hchild := rawProductChildren_of_reachable T U sign
      (nonzero_leaf_reachable T sign α hα) (nonzero_leaf_reachable U sign β hβ) j
    have hsumj := congrFun hcoords j
    change exponentCoordinates m α j + exponentCoordinates m β j = ν j at hsumj
    rw [hcoords, hsumj] at hchild
    exact habsent hchild

theorem rawProductTree_array (T U : PacketTree m n b) (sign : Bool) :
    (rawProductTree T U).array sign = T.array sign * U.array sign := rfl

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.rawChildSum_left_finite
#print axioms Hilbert16.PacketCalculus.rawProductChildren_left_finite
#print axioms Hilbert16.PacketCalculus.rawProductChild_of_prefixFiber
#print axioms Hilbert16.PacketCalculus.nonzero_leaf_reachable
#print axioms Hilbert16.PacketCalculus.rawProductChildren_of_reachable
#print axioms Hilbert16.PacketCalculus.rawProductTree
