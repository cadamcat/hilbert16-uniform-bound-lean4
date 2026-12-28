import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestMonomialDead
import Hilbert16.CleanRoom.Tools.RetestMonomialPrefixes
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.FlagSequences.ExponentTransport
/-! # The retained Taylor terms of a displayed exponential monomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- The nonnegative powers of original dependent background
exponentials extend by zero on the inserted rows. -/
def retainedPowers (a : Fin E.m → ℕ) : Fin D.m → ℕ :=
  fun j => if h : j ∈ range p.node then a h.choose else 0

theorem retainedPowers_old (a : Fin E.m → ℕ) (j : Fin E.m) :
    p.retainedPowers a (p.node j) = a j := by
  let h : p.node j ∈ range p.node := ⟨j,rfl⟩
  have choice : h.choose = j := p.node.injective h.choose_spec
  simp only [retainedPowers,dif_pos h,choice]

theorem retainedPowers_new (a : Fin E.m → ℕ) {j : Fin D.m} (fresh : j ∉ range p.node) :
    p.retainedPowers a j = 0 := by simp only [retainedPowers,dif_neg fresh]

/-- The old coefficient, original background factors and remaining
rate vector are transported through the same insertion. -/
def retainedTerm {d e : ℕ} (he : e ≤ D.m) (τ : TaylorTerm E.m d) : TaylorTerm D.m e where
  coeff := τ.coeff
  factors := τ.factors.map fun f => (p.node f.1,p.retainedPrefix he f.2)
  background := p.retainedPowers τ.background
  rate := extendScaleCoefficient p.node τ.rate

/-- Product terms retain the same scalar coefficient and concatenate
exactly the same original background factors. -/
theorem retainedTerm_mul {d e : ℕ} (he : e ≤ D.m) (τ σ : TaylorTerm E.m d) :
    p.retainedTerm he (τ.mul σ) = (p.retainedTerm he τ).mul (p.retainedTerm he σ) := by
  change (⟨τ.coeff*σ.coeff,(τ.factors++σ.factors).map _,p.retainedPowers (τ.background+σ.background),
    extendScaleCoefficient p.node (τ.rate+σ.rate)⟩ : TaylorTerm D.m e) = _
  unfold TaylorTerm.mul retainedTerm
  rw [List.map_append]
  congr 1
  · funext j
    by_cases kept : j ∈ range p.node
    · obtain ⟨l,rfl⟩ := kept
      simp only [retainedPowers_old,Pi.add_apply]
    · simp only [retainedPowers_new _ _ kept,Pi.add_apply,zero_add]
  · funext j
    by_cases kept : j ∈ range p.node
    · obtain ⟨l,rfl⟩ := kept
      simp only [extendScaleCoefficient_old,Pi.add_apply]
    · simp only [extendScaleCoefficient_new _ _ _ kept,Pi.add_apply,zero_add]

theorem retainedTerm_smul {d e : ℕ} (he : e ≤ D.m) (c : ℂ) (τ : TaylorTerm E.m d) :
    p.retainedTerm he (τ.smul c) = (p.retainedTerm he τ).smul c := rfl

/-- A dependent-scale factor uses only its retained triangular row. -/
theorem retainedTerm_dependentScale {d e : ℕ} (he : e+1 ≤ D.m) (l : Fin E.m) (dep : l ∉ range E.F.freeNode) :
    p.retainedTerm he (BandExpansion.dependentScale E.F (d := d) l) =
      BandExpansion.dependentScale D.F (d := e) (p.node l) := by
  unfold retainedTerm BandExpansion.dependentScale
  congr 1
  · funext j
    by_cases kept : j ∈ range p.node
    · obtain ⟨q,rfl⟩ := kept
      simp [retainedPowers_old,Pi.single_apply,p.node.injective.eq_iff]
    · have ne : j ≠ p.node l := fun eq => kept ⟨l,eq.symm⟩
      simp [retainedPowers_new _ _ kept,Pi.single_apply,ne]
  · funext j
    by_cases kept : j ∈ range p.node
    · obtain ⟨q,rfl⟩ := kept
      rw [extendScaleCoefficient_old,p.coefficients l dep q]
    · rw [extendScaleCoefficient_new _ _ _ kept,p.unused l dep j kept,neg_zero]

/-- At a retained band the base term discards exactly the corresponding
old ordinary-rate prefix and preserves its remaining monomial. -/
theorem retainedTerm_baseTerm (i : Fin E.m) (τ : TaylorTerm E.m i.val) :
    p.retainedTerm (p.node i).isLt (BandExpansion.baseTerm τ) =
      BandExpansion.baseTerm (p.retainedTerm (p.node i).isLt.le τ) := by
  unfold retainedTerm BandExpansion.baseTerm BandExpansion.laterRate
  congr 1
  funext j
  by_cases kept : j ∈ range p.node
  · obtain ⟨q,rfl⟩ := kept
    rw [extendScaleCoefficient_old]
    change (if i.val < q.val then τ.rate q else 0) =
      (if (p.node i).val < (p.node q).val then extendScaleCoefficient p.node τ.rate (p.node q) else 0)
    rw [extendScaleCoefficient_old]
    change (if i.val < q.val then τ.rate q else 0) = (if (p.node i).val < (p.node q).val then τ.rate q else 0)
    by_cases h : i.val < q.val
    · have h' : (p.node i).val < (p.node q).val := p.node.lt_iff_lt.mpr h
      rw [if_pos h,if_pos h']
    · have h' : ¬ (p.node i).val < (p.node q).val := fun ht => h (p.node.lt_iff_lt.mp ht)
      rw [if_neg h,if_neg h']
  · rw [extendScaleCoefficient_new _ _ _ kept]
    split_ifs
    · exact (extendScaleCoefficient_new _ _ _ kept).symm
    · rfl

/-- The initial pure monomial has no background factors or background
powers, and its exponent is the extended original exponent. -/
theorem retainedTerm_monomial (γ : Space E.m) :
    p.retainedTerm (Nat.zero_le D.m) (TaylorTerm.monomial (d := 0) γ) =
      TaylorTerm.monomial (extendScaleCoefficient p.node γ) := by
  unfold retainedTerm TaylorTerm.monomial
  congr 1
  funext j
  by_cases kept : j ∈ range p.node
  · obtain ⟨q,rfl⟩ := kept
    exact p.retainedPowers_old 0 q
  · exact p.retainedPowers_new 0 kept

#print axioms retainedTerm_mul
#print axioms retainedTerm_dependentScale
#print axioms retainedTerm_baseTerm

end Hilbert16.CleanRoom.Retention
