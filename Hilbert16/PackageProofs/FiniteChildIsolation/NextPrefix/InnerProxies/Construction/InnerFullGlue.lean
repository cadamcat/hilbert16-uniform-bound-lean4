import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerGluings
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerLateralGlue
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.OpenDomains
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RawLogGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RootNarrowing1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RootNarrowing2
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Full Glue

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The two level-`q` lateral gluings of the logarithms of index `l` agree on
the overlap of the root-clipped lateral domains: there both are the root
determinations, whose logarithms agree. -/
theorem innerLateralGlue_log_eq_on_rootClipped_overlap (G : CoupledFamily A E p ell) (i : ι)
    (q : Fin m) (hq : q ≤ p) (l : Fin m) :
    EqOn (innerLateralGlue G i true q hq
        (fun j => ((A.test i).geometry.determination true j).logarithm l))
      (innerLateralGlue G i false q hq
        (fun j => ((A.test i).geometry.determination false j).logarithm l))
      (coupledDomain (rootClippedGeometry (A.test i).geometry) true q ∩
        coupledDomain (rootClippedGeometry (A.test i).geometry) false q) := by
  intro z hz
  obtain ⟨hleft, hright⟩ := rootClipped_overlap_in_root_interiors
    (A.test i).geometry C.firstBand_zero hz
  have hrootq : C.firstBand ≤ q := by
    change C.firstBand.val ≤ q.val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  calc
    _ = ((A.test i).geometry.determination true C.firstBand).logarithm l z :=
      ((innerLateralGlue_local G i true q hq _).1 C.firstBand hrootq z
        (coupledInterior_subset_closedInterior _ _ _ _ hleft)).eq_of_nhds
    _ = ((A.test i).geometry.determination false C.firstBand).logarithm l z :=
      root_logarithms_eq (E i) hleft.1 hright.1 l
    _ = _ := ((innerLateralGlue_local G i false q hq
      (fun j => ((A.test i).geometry.determination false j).logarithm l)).1 C.firstBand hrootq z
        (coupledInterior_subset_closedInterior _ _ _ _ hright)).eq_of_nhds.symm

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The same agreement for the scales, which are the exponentials of the
root logarithms there. -/
theorem innerLateralGlue_scale_eq_on_rootClipped_overlap (G : CoupledFamily A E p ell) (i : ι)
    (q : Fin m) (hq : q ≤ p) (l : Fin m) :
    EqOn (innerLateralGlue G i true q hq
        (fun j => ((A.test i).geometry.determination true j).scale l))
      (innerLateralGlue G i false q hq
        (fun j => ((A.test i).geometry.determination false j).scale l))
      (coupledDomain (rootClippedGeometry (A.test i).geometry) true q ∩
        coupledDomain (rootClippedGeometry (A.test i).geometry) false q) := by
  intro z hz
  obtain ⟨hleft, hright⟩ := rootClipped_overlap_in_root_interiors
    (A.test i).geometry C.firstBand_zero hz
  have hrootq : C.firstBand ≤ q := by
    change C.firstBand.val ≤ q.val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  calc
    _ = ((A.test i).geometry.determination true C.firstBand).scale l z :=
      ((innerLateralGlue_local G i true q hq _).1 C.firstBand hrootq z
        (coupledInterior_subset_closedInterior _ _ _ _ hleft)).eq_of_nhds
    _ = ((A.test i).geometry.determination false C.firstBand).scale l z := by
      simp only [BandDetermination.scale, root_logarithms_eq (E i) hleft.1 hright.1 l]
    _ = _ := ((innerLateralGlue_local G i false q hq
      (fun j => ((A.test i).geometry.determination false j).scale l)).1 C.firstBand hrootq z
        (coupledInterior_subset_closedInterior _ _ _ _ hright)).eq_of_nhds.symm

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The full level-`q` gluing keeps either lateral representative on its own
root-clipped side, and is smooth on the open union of the two sides. -/
theorem innerFullGlue_local (G : CoupledFamily A E p ell) (i : ι) (q : Fin m) (hq : q ≤ p)
    (l : Fin m) :
    (∀ sign, EqOn (innerFullScale G i l q hq)
      (innerLateralGlue G i sign q hq
        (fun j => ((A.test i).geometry.determination sign j).scale l))
      (coupledDomain (rootClippedGeometry (A.test i).geometry) sign q)) ∧
    (∀ sign, EqOn (innerFullLog G i l q hq)
      (innerLateralGlue G i sign q hq
        (fun j => ((A.test i).geometry.determination sign j).logarithm l))
      (coupledDomain (rootClippedGeometry (A.test i).geometry) sign q)) ∧
    IsOpen (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q) ∧
    ContDiffOn ℝ 1 (innerFullScale G i l q hq)
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q) ∧
    ContDiffOn ℝ 1 (innerFullLog G i l q hq)
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q) := by
  have hopen : ∀ sign, IsOpen (coupledDomain (rootClippedGeometry (A.test i).geometry) sign q) :=
    fun sign => rootClipped_coupledDomain_isOpen (A.test i).geometry C.firstBand_zero sign q
      (isOpen_coupledDomain (A.test i).geometry sign q)
  have hscale := innerLateralGlue_scale_eq_on_rootClipped_overlap G i q hq l
  have hlog := innerLateralGlue_log_eq_on_rootClipped_overlap G i q hq l
  have hsub (sign : Bool) :
      coupledDomain (rootClippedGeometry (A.test i).geometry) sign q ⊆
        coupledDomain (A.test i).geometry sign q :=
    (rootClippedNarrowing (A.test i).geometry q).coupled_subset sign
  have hlogSmooth (sign : Bool) (j : Fin m) :
      ContDiffOn ℝ 1 (((A.test i).geometry.determination sign j).logarithm l)
        ((A.test i).geometry.determination sign j).domain :=
    (((A.test i).geometry.determination sign j).logarithm_smooth l).of_le (by simp)
  have hscaleSmooth (sign : Bool) (j : Fin m) :
      ContDiffOn ℝ 1 (((A.test i).geometry.determination sign j).scale l)
        ((A.test i).geometry.determination sign j).domain :=
    (hlogSmooth sign j).cexp
  unfold innerFullScale innerFullLog innerFullGlue
  refine ⟨fun sign => lateralGlue_eqOn hscale sign, fun sign => lateralGlue_eqOn hlog sign, ?_,
    ?_, ?_⟩
  · have heq : fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q =
        ⋃ sign, coupledDomain (rootClippedGeometry (A.test i).geometry) sign q := by
      ext z
      simp only [fullCoupledDomain, mem_ofPred_eq, mem_iUnion]
    rw [heq]
    exact isOpen_iUnion hopen
  · exact contDiffOn_lateralGlue hopen hscale (fun sign =>
      ((innerLateralGlue_local G i sign q hq _).2.2 (hscaleSmooth sign)).mono (hsub sign))
  · exact contDiffOn_lateralGlue hopen hlog (fun sign =>
      ((innerLateralGlue_local G i sign q hq _).2.2 (hlogSmooth sign)).mono (hsub sign))

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
