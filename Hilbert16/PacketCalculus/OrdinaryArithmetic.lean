import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-!
# Finite arithmetic on actual ordinary coefficient functions

Finite products and sums retain explicit holomorphic representatives on
the original common ordinary room and compute the corresponding analytic
germs. Replacing a coefficient by an equal germ preserves that function.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set Filter
open scoped Topology BigOperators

variable {n : ℕ} {b : Space n}

/-- An actual product of two holomorphic coefficient representatives.
Source: 04-calculus.tex:245–268. -/
def ordinaryCoefficientMul {c d : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b c) (B : OrdinaryCoefficient n b d) :
    OrdinaryCoefficient n b (c * d) where
  domain := A.domain ∩ B.domain
  domain_open := A.domain_open.inter B.domain_open
  contains_germ := ⟨A.contains_germ, B.contains_germ⟩
  value := fun x => A.value x * B.value x
  analytic := (A.analytic.mono inter_subset_left).mul (B.analytic.mono inter_subset_right)
  coefficient_germ := by
    change ((fun t : Space n => A.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) *
      ((fun t : Space n => B.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = _
    rw [A.coefficient_germ, B.coefficient_germ]
    rfl

/-- A fixed finite sum is defined on the intersection of all ordinary
rooms, which still contains the original ordinary germ point. -/
def ordinaryCoefficientSum {ι : Type} [Fintype ι] {c : ι → ComplexOrdinaryGerm b}
    (A : ∀ i, OrdinaryCoefficient n b (c i)) : OrdinaryCoefficient n b (∑ i, c i) where
  domain := ⋂ i, (A i).domain
  domain_open := isOpen_iInter_of_finite fun i => (A i).domain_open
  contains_germ := mem_iInter.mpr fun i => (A i).contains_germ
  value := fun x => ∑ i, (A i).value x
  analytic := by
    intro x hx
    apply Finset.analyticAt_fun_sum
    intro i _
    exact (A i).analytic x (mem_iInter.mp hx i)
  coefficient_germ := by
    let f : ι → Space n → ℂ := fun i t => (A i).value (fun j => (t j : ℂ))
    have hf : (fun t : Space n => ∑ i, f i t) = ∑ i, f i := by
      funext t
      simp only [Finset.sum_apply]
    change Germ.coeRingHom (𝓝 b) (fun t => ∑ i, f i t) = _
    rw [hf, map_sum]
    calc
      (∑ i, Germ.coeRingHom (𝓝 b) (f i)) = ∑ i, ((c i : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (A i).coefficient_germ
      _ = _ := (map_sum (complexAnalyticGermSubring b).subtype c Finset.univ).symm

/-- Rewriting the germ does not change the actual domain or function. -/
def ordinaryCoefficientRewrite {c d : ComplexOrdinaryGerm b} (h : c = d)
    (A : OrdinaryCoefficient n b c) : OrdinaryCoefficient n b d where
  domain := A.domain
  domain_open := A.domain_open
  contains_germ := A.contains_germ
  value := A.value
  analytic := A.analytic
  coefficient_germ := A.coefficient_germ.trans (congrArg Subtype.val h)

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.ordinaryCoefficientMul
#print axioms Hilbert16.PacketCalculus.ordinaryCoefficientSum
#print axioms Hilbert16.PacketCalculus.ordinaryCoefficientRewrite
