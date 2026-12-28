import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ZeroTargets.Pending.TerminalInputsBasic
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
import Hilbert16.ZeroTargets.TerminalSourceInputs
/-!
# The exact defect of the terminal value

The ∂̄-defect of the normalized value is the sum of the normalized sources, since the normalizer is
holomorphic.
Source: 03-separation.tex:435–500,1065–1147,1226–1238.
-/

noncomputable section

namespace Hilbert16.ZeroTargets

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

namespace TerminalSourceInputs

variable {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell} {a : ℝ}
  {last : p.val + 1 = m}

/-- The exact defect of the normalized value, for any sources with the normalized source values.
Source: 03-separation.tex:435–500,1065–1147,1226–1238. -/
theorem exact_defect (I : TerminalSourceInputs G a last)
    (src : ∀ (sign : Bool) (q : Fin (G.coupled.packet () sign).sourceCount),
      PacketSource (G.evaluation ()) sign ((G.coupled.packet () sign).sourceBand q)
        G.control.far.threshold)
    (hsrc : ∀ sign q z,
      (src sign q).value z = ((G.coupled.packet () sign).source q).value z * I.normalizer z)
    (sign : Bool) (z : ℂ) (hz : z ∈ terminalCoupledDomain I.narrowing.geometry sign p)
    (hzleft : I.fieldLeft < z.re) :
    fderiv ℝ (I.value sign) z Complex.I - Complex.I * fderiv ℝ (I.value sign) z 1 =
      ∑ q, (src sign q).value z := by
  have hzCoupledN : z ∈ coupledDomain I.narrowing.geometry sign p := hz.1
  have hzCoupled : z ∈ coupledDomain G.test.geometry sign p :=
    I.narrowing.coupled_subset sign hzCoupledN
  have hzCoupled' := hzCoupled
  obtain ⟨j, hj, hroom, hheight⟩ := hzCoupled'
  have hzpath : z ∈ G.test.path.domain :=
    G.test.geometry.path_domain sign j hroom
  have hw := I.inWindow_of_leftEdge (I.leftEdge_le_fieldLeft.trans hzleft.le)
  let f : ℂ → ℂ := (G.coupled.packet () sign).value
  have hfd : DifferentiableAt ℝ f z :=
    ((G.coupled.packet () sign).smooth z hzCoupled hw).differentiableAt (by norm_num)
  have hnormAt : AnalyticAt ℂ I.normalizer z :=
    terminalNormalizer_analytic I.lastFree a z hzpath
  have hgd : DifferentiableAt ℝ I.normalizer z :=
    hnormAt.differentiableAt.restrictScalars ℝ
  have hnormalizerDefect :
      fderiv ℝ I.normalizer z Complex.I - Complex.I * fderiv ℝ I.normalizer z 1 = 0 := by
    have hcomplex := hnormAt.differentiableAt.hasFDerivAt.restrictScalars ℝ
    rw [hcomplex.fderiv]
    change (fderiv ℂ I.normalizer z) Complex.I -
      Complex.I * (fderiv ℂ I.normalizer z) 1 = 0
    have hlinear := (fderiv ℂ I.normalizer z).map_smul Complex.I (1 : ℂ)
    simpa only [smul_eq_mul, mul_one, sub_eq_zero] using hlinear
  have hproduct :
      fderiv ℝ (fun w => f w * I.normalizer w) z Complex.I -
          Complex.I * fderiv ℝ (fun w => f w * I.normalizer w) z 1 =
        I.normalizer z * (fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1) := by
    have hprodI := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I)
      (fderiv_mul hfd hgd)
    have hprod1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1)
      (fderiv_mul hfd hgd)
    have hprodI' :
        fderiv ℝ (fun w => f w * I.normalizer w) z Complex.I =
          f z * fderiv ℝ I.normalizer z Complex.I +
            I.normalizer z * fderiv ℝ f z Complex.I := by
      change fderiv ℝ (f * I.normalizer) z Complex.I = _
      simpa [smul_eq_mul, mul_comm] using hprodI
    have hprod1' :
        fderiv ℝ (fun w => f w * I.normalizer w) z 1 =
          f z * fderiv ℝ I.normalizer z 1 +
            I.normalizer z * fderiv ℝ f z 1 := by
      change fderiv ℝ (f * I.normalizer) z 1 = _
      simpa [smul_eq_mul, mul_comm] using hprod1
    have hnormRelation : fderiv ℝ I.normalizer z Complex.I =
        Complex.I * fderiv ℝ I.normalizer z 1 :=
      sub_eq_zero.mp hnormalizerDefect
    rw [hprodI', hprod1', hnormRelation]
    calc
      _ = f z * (Complex.I * fderiv ℝ I.normalizer z 1) +
            I.normalizer z * fderiv ℝ f z Complex.I -
            Complex.I * (f z * fderiv ℝ I.normalizer z 1 +
              I.normalizer z * fderiv ℝ f z 1) := by ring
      _ = I.normalizer z * (fderiv ℝ f z Complex.I -
            Complex.I * fderiv ℝ f z 1) := by ring
  have hold := (G.coupled.packet () sign).exact_defect z hzCoupled hw
  change fderiv ℝ (I.value sign) z Complex.I -
      Complex.I * fderiv ℝ (I.value sign) z 1 = _
  rw [show I.value sign = fun w => f w * I.normalizer w from rfl, hproduct, hold]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [hsrc sign q z]
  ring

end TerminalSourceInputs

end Hilbert16.ZeroTargets
