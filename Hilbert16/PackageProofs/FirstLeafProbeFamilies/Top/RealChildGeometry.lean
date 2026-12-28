import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.EarlierRawComparison
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.PieceValues
/-!
# Comparing the actual band determinations on the real ray

Controlled Taylor agreement identifies each background with its real
reference, and triangular dependence identifies the logarithms.
Source: 03-separation.tex:104–112,1104–1111; 02-flags.tex:735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies.RealChildIdentity
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem mem_room_firstBand {P : FreePath F} (geom : AngularGeometry P)
    (sign : Bool) {q : Fin m} {u : ℝ}
    (hz : (u : ℂ) ∈ coupledDomain geom sign q) :
    (u : ℂ) ∈ (geom.room sign C.firstBand).domain := by
  obtain ⟨j, hj, hzj, _⟩ := hz
  have h1 : (geom.room sign j).start < u := hzj.1
  have h2 : (geom.room sign C.firstBand).start < u := by
    rw [geom.common_start sign C.firstBand]
    rw [← geom.common_start sign j]
    exact h1
  exact geom.root_ray C.firstBand C.firstBand_zero sign u h2

theorem commonStart_lt_of_mem_coupledDomain {P : FreePath F}
    (geom : AngularGeometry P) (sign : Bool) {q : Fin m} {u : ℝ}
    (hz : (u : ℂ) ∈ coupledDomain geom sign q) :
    geom.commonStart < u := by
  obtain ⟨j, hj, hzj, _⟩ := hz
  have h1 : (geom.room sign j).start < u := hzj.1
  rw [geom.common_start sign j] at h1
  exact h1

theorem mem_coupledInterior_firstBand {P : FreePath F} (geom : AngularGeometry P)
    (sign : Bool) (q : Fin m) {u : ℝ} (hstart : geom.commonStart < u) :
    (u : ℂ) ∈ coupledInterior geom sign C.firstBand q := by
  have hroomstart : (geom.room sign C.firstBand).start < u := by
    rw [geom.common_start sign C.firstBand]
    exact hstart
  refine ⟨geom.root_ray C.firstBand C.firstBand_zero sign u hroomstart, ?_, ?_⟩
  · intro h
    rw [C.firstBand_zero] at h
    exact absurd h (lt_irrefl 0)
  · intro _
    have hsmall := (geom.room sign C.firstBand).collar_small u hroomstart
    have hsh : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
    rw [hsh]
    have h1 : 0 < (geom.room sign C.firstBand).good u := hsmall.1
    have h2 : (geom.room sign C.firstBand).collarWidth u <
        (geom.room sign C.firstBand).good u / 4 := hsmall.2
    simp only [Complex.ofReal_re]
    linarith

theorem logarithms_eq_of_geometries {P P' : FreePath F}
    (geom : AngularGeometry P) (geom' : AngularGeometry P') (hfree : P.freeLog = P'.freeLog)
    {sign sign' : Bool} {j j' : Fin m} {z : ℂ}
    (hz : z ∈ (geom.room sign j).domain) (hz' : z ∈ (geom'.room sign' j').domain)
    (hbackground : ∀ l, (geom.determination sign j).background z l =
      (geom'.determination sign' j').background z l) (l : Fin m) :
    (geom.determination sign j).logarithm l z =
      (geom'.determination sign' j').logarithm l z := by
  let Vb := geom.determination sign j
  let Wb := geom'.determination sign' j'
  have hV : z ∈ Vb.domain := geom.domain_inside sign j hz
  have hW : z ∈ Wb.domain := geom'.domain_inside sign' j' hz'
  have h : ∀ d : ℕ, ∀ r : Fin m, m - r.val = d → Vb.logarithm r z = Wb.logarithm r z := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro r hr
      by_cases hfreeNode : r ∈ Set.range F.freeNode
      · obtain ⟨t, rfl⟩ := hfreeNode
        rw [Vb.free_identity z hV t, Wb.free_identity z hW t, hfree]
      · rw [Vb.dependency_identity z hV r hfreeNode,
          Wb.dependency_identity z hW r hfreeNode, hbackground r]
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        by_cases hrs : r < s
        · have hs : m - s.val < d := by
            have := s.isLt
            change r.val < s.val at hrs
            omega
          rw [ih (m - s.val) hs s rfl]
        · simp only [F.triangular r s (le_of_not_gt hrs), Complex.ofReal_zero, zero_mul]
  exact h (m - l.val) l rfl

theorem realTaylor_zero (N : ℕ) (f : ℝ → ℂ) (u : ℝ) :
    realTaylor N f u 0 = f u := by
  unfold realTaylor realJet
  rw [Finset.sum_eq_single 0]
  · simp
  · intro h _ hh
    rw [Complex.ofReal_zero, mul_zero, zero_pow hh, zero_div, zero_mul]
  · intro h0
    simp at h0

theorem background_eq_reference {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool) (j : Fin m)
    {u : ℝ} (hz : (u : ℂ) ∈ ((A.test i).geometry.room sign j).domain) (l : Fin m) :
    ((A.test i).geometry.determination sign j).background (u : ℂ) l =
      (((A.test i).path.referenceBackground u l : ℝ) : ℂ) := by
  have hdom : (u : ℂ) ∈ (A.backgroundControl i sign j l).domain :=
    A.background_domain i sign j l ⟨hz, (A.test i).cut_le_re_of_mem_room hz⟩
  have hdom' : (u : ℂ) + Complex.I * (0 : ℝ) ∈ (A.backgroundControl i sign j l).domain := by
    simpa using hdom
  have hcmp := (A.backgroundControl i sign j l).comparison 0 (Nat.zero_le _) u 0 hdom'
  have hleft : realJet 0
      (fun w => (A.backgroundControl i sign j l).value ((u : ℂ) + Complex.I * w)) 0 =
      (A.backgroundControl i sign j l).value (u : ℂ) := by
    simp [realJet]
  have hright : realJet 0
      (realTaylor R.taylorOrder (A.backgroundControl i sign j l).reference u) 0 =
      (((A.test i).path.referenceBackground u l : ℝ) : ℂ) := by
    simp only [realJet, Function.iterate_zero, id_eq]
    rw [realTaylor_zero, A.background_reference i sign j l u]
  rw [hleft, hright] at hcmp
  have hpow : (0 : ℝ) ^ (R.taylorOrder + 1 - 0) = 0 := by
    rw [Nat.sub_zero]
    exact zero_pow (Nat.succ_ne_zero _)
  rw [abs_zero, hpow, mul_zero] at hcmp
  have hnorm : ‖(A.backgroundControl i sign j l).value (u : ℂ) -
      (((A.test i).path.referenceBackground u l : ℝ) : ℂ)‖ = 0 :=
    le_antisymm hcmp (norm_nonneg _)
  have hval : (A.backgroundControl i sign j l).value (u : ℂ) =
      (((A.test i).path.referenceBackground u l : ℝ) : ℂ) :=
    sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  calc
    ((A.test i).geometry.determination sign j).background (u : ℂ) l
        = (A.backgroundControl i sign j l).value (u : ℂ) :=
      ((A.background_value i sign j l) hz).symm
    _ = (((A.test i).path.referenceBackground u l : ℝ) : ℂ) := hval



end Hilbert16.PackageProofs.FirstLeafProbeFamilies.RealChildIdentity
