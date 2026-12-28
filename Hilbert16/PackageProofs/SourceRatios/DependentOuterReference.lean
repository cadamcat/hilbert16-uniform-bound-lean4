import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top.SecondaryCosine
/-!
# Outer scale bounds for dependent reference logarithms

Source: 03-separation.tex:670–715.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A dependent reference logarithm whose leading child is the outer index is
at most a fixed multiple of the outer scale plus the background bound. -/
theorem referenceLog_dependent_le_outer_scale (i : ι) {r : Fin m} {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) (hr : r ∉ Set.range F.freeNode)
    (hbefore : ∀ l, l < p → F.coefficient r l = 0)
    (horder : ∀ l, p ≤ l → (A.test i).path.referenceLog l u ≤ (A.test i).path.referenceLog p u) :
    (A.test i).path.referenceLog r u ≤
      (∑ l, |F.coefficient r l|) * (A.test i).path.scale p u + A.commonBound := by
  have hpath : (A.test i).path.start < u := (A.test i).geometry.path_start.trans_lt hu
  rw [(A.test i).path.dependent_agreement r u hpath hr]
  have hbg := controlled_referenceBackground_abs_le A i true p r hu
  have hterm : ∀ l, F.coefficient r l * Real.exp ((A.test i).path.referenceLog l u) ≤
      |F.coefficient r l| * (A.test i).path.scale p u := by
    intro l
    rcases lt_or_ge l p with hlp | hpl
    · rw [hbefore l hlp, zero_mul]; exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    · calc F.coefficient r l * Real.exp ((A.test i).path.referenceLog l u) ≤
          |F.coefficient r l| * Real.exp ((A.test i).path.referenceLog l u) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |F.coefficient r l| * (A.test i).path.scale p u :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (horder l hpl)) (abs_nonneg _)
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hterm l
  rw [← Finset.sum_mul] at hsum
  linarith [le_abs_self ((A.test i).path.referenceBackground u r)]

end Hilbert16.PackageProofs.SourceRatios
