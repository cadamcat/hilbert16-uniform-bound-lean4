import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.OuterPhase
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffLeading
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.PackageProofs.SourceRatios.PointCutoffLog
/-!
# Dependent logarithms on outer side expressions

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

/-- When the leading child of a dependent node is the outer index, the selected
side weight absorbs the signed later coefficients: the dependent logarithm is
at least the leading coefficient times the band's side expression, up to the
common bounded background. -/
theorem dependent_log_ge_outer_side_expression (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hjp : j ≤ p)
    (him : |z.im| ≤ 1) (hr : r ∉ Set.range F.freeNode) (hrp : r < p)
    (hpositive : 0 < F.coefficient r p)
    (hbefore : ∀ l, l < p → F.coefficient r l = 0) :
    F.coefficient r p *
        ((((A.test i).geometry.determination sign j).scale p z).re -
          (A.test i).geometry.sideWeight * ∑ l ∈ Finset.univ.filter (p < ·),
            (((A.test i).geometry.determination sign j).scale l z).re) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  classical
  let geometry := (A.test i).geometry
  let x : Fin m → ℝ := fun l => ((geometry.determination sign j).scale l z).re
  have hx (l : Fin m) (hpl : p < l) : 0 ≤ x l :=
    (Hilbert16.PackageProofs.HolomorphicProxies.scale_re_pos_on_band geometry (hjp.trans hpl.le) hz).le
  have hweight := Q.leading_buffer i r p hr hrp hpositive hbefore
  have hlater (l : Fin m) (_hpl : p < l) :
      -(F.coefficient r p * geometry.sideWeight) ≤ F.coefficient r l := by
    have hsum : |F.coefficient r l| ≤ ∑ t, |F.coefficient r t| :=
      Finset.single_le_sum (fun t _ => abs_nonneg (F.coefficient r t)) (Finset.mem_univ l)
    have htotal : 0 ≤ ∑ t, |F.coefficient r t| := Finset.sum_nonneg fun t _ => abs_nonneg _
    have hneg := neg_abs_le (F.coefficient r l)
    dsimp only [geometry] at *
    nlinarith
  have hsum := affine_sum_ge_inward_buffer (F.coefficient r) x p hpositive.le hbefore
    (fun l hl => hx l hl) hlater (B := x p - geometry.sideWeight *
      ∑ l ∈ Finset.univ.filter (p < ·), x l) (by linarith)
  have hbackground := controlled_background_norm_le A (r := r) hz him
  have hbound : -((R.taylorOrder + 2 : ℝ) * A.commonBound) ≤
      ((geometry.determination sign j).background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  rw [dependent_real_equation (A.test i).geometry hz hr]
  change _ ≤ ∑ l, F.coefficient r l * x l +
    ((geometry.determination sign j).background z r).re
  linarith

end Hilbert16.PackageProofs.SourceRatios
