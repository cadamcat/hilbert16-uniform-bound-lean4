import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CoupledFamilyAssembly
/-!
# Common constants of finitely many coupled packets

Finitely many coupled packets have a common source count, a common positive
lower bound of their source precisions, cost comparisons and join precisions,
and a common upper bound of their prefactors and join constants.
Source: 03-separation.tex:174–205.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

theorem exists_coupled_family_constants [Finite ι] {H : RateThreshold m}
    (packet : ∀ i sign, CoupledPacket (E i) sign p ell H) :
    ∃ (sourceCount : ℕ) (sourcePrecision commonBound : ℝ),
      0 < sourcePrecision ∧ 0 < commonBound ∧
      (∀ i sign, (packet i sign).sourceCount ≤ sourceCount) ∧
      (∀ i sign q, sourcePrecision ≤ ((packet i sign).source q).precision) ∧
      (∀ i sign q, ((packet i sign).source q).prefactor ≤ commonBound) ∧
      (∀ i sign q, sourcePrecision ≤ ((packet i sign).source q).costLower) ∧
      (∀ i sign, sourcePrecision ≤ (packet i sign).joinPrecision) ∧
      (∀ i sign, (packet i sign).joinConstant ≤ commonBound) := by
  have : Fintype ι := Fintype.ofFinite ι
  let Pairs := Σ (p : ι × Bool), Fin (packet p.1 p.2).sourceCount
  have : Fintype Pairs := inferInstance
  let sourceCount := (Finset.univ : Finset (ι × Bool)).sup (fun p => (packet p.1 p.2).sourceCount)
  let S_join : Finset ℝ := Finset.image (fun p : ι × Bool => (packet p.1 p.2).joinPrecision) Finset.univ
  let S_prec : Finset ℝ := Finset.image (fun pq : Pairs => ((packet pq.1.1 pq.1.2).source pq.2).precision) Finset.univ
  let S_cost : Finset ℝ := Finset.image (fun pq : Pairs => ((packet pq.1.1 pq.1.2).source pq.2).costLower) Finset.univ
  let S : Finset ℝ := insert 1 (S_join ∪ (S_prec ∪ S_cost))
  have hSne : S.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let sourcePrecision : ℝ := S.inf' hSne id
  let commonBound : ℝ :=
    1 + (∑ p : ι × Bool, (packet p.1 p.2).joinConstant) +
      (∑ pq : Pairs, ((packet pq.1.1 pq.1.2).source pq.2).prefactor)
  have hsum1 : 0 ≤ ∑ p : ι × Bool, (packet p.1 p.2).joinConstant :=
    Finset.sum_nonneg fun p _ => (packet p.1 p.2).joinConstant_positive.le
  have hsum2 : 0 ≤ ∑ pq : Pairs, ((packet pq.1.1 pq.1.2).source pq.2).prefactor :=
    Finset.sum_nonneg fun pq _ => ((packet pq.1.1 pq.1.2).source pq.2).prefactor_positive.le
  have hBoundPos : 0 < commonBound := by
    dsimp [commonBound]
    linarith
  have hPrecPos : 0 < sourcePrecision := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact zero_lt_one
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · rw [Finset.mem_image] at hx
      rcases hx with ⟨p, -, rfl⟩
      exact (packet p.1 p.2).joinPrecision_positive
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · rw [Finset.mem_image] at hx
      rcases hx with ⟨pq, -, rfl⟩
      exact ((packet pq.1.1 pq.1.2).source pq.2).precision_positive
    · rw [Finset.mem_image] at hx
      rcases hx with ⟨pq, -, rfl⟩
      exact ((packet pq.1.1 pq.1.2).source pq.2).costLower_positive
  refine ⟨sourceCount, sourcePrecision, commonBound, hPrecPos, hBoundPos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i sign
    exact Finset.le_sup (f := fun p : ι × Bool => (packet p.1 p.2).sourceCount) (Finset.mem_univ (i, sign))
  · intro i sign q
    have hmem : ((packet i sign).source q).precision ∈ S := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      apply Finset.mem_union_left
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨(i, sign), q⟩ : Pairs))
    exact Finset.inf'_le id hmem
  · intro i sign q
    have hle : ((packet i sign).source q).prefactor ≤ ∑ pq : Pairs, ((packet pq.1.1 pq.1.2).source pq.2).prefactor :=
      Finset.single_le_sum (fun pq _ => ((packet pq.1.1 pq.1.2).source pq.2).prefactor_positive.le)
        (Finset.mem_univ (⟨(i, sign), q⟩ : Pairs))
    dsimp [commonBound]
    linarith
  · intro i sign q
    have hmem : ((packet i sign).source q).costLower ∈ S := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      apply Finset.mem_union_right
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨(i, sign), q⟩ : Pairs))
    exact Finset.inf'_le id hmem
  · intro i sign
    have hmem : (packet i sign).joinPrecision ∈ S := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_left
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (i, sign))
    exact Finset.inf'_le id hmem
  · intro i sign
    have hle : (packet i sign).joinConstant ≤ ∑ p : ι × Bool, (packet p.1 p.2).joinConstant :=
      Finset.single_le_sum (fun p _ => (packet p.1 p.2).joinConstant_positive.le) (Finset.mem_univ (i, sign))
    dsimp [commonBound]
    linarith

end Hilbert16.Separation
