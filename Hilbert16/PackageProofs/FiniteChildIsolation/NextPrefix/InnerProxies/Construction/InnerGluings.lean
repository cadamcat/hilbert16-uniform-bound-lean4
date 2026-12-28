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
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.DefectCorrection
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.LogLift
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RawLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RootNarrowing1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SeamExtension
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Gluings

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

/-- The selected cutoffs of the joins below level `q`, extended by their
constant outer values; zero from index `q` on. -/
noncomputable def innerJoinSequence (G : CoupledFamily A E p ell) (i : ι) (sign : Bool)
    (q : Fin m) (hq : q ≤ p) (z : ℂ) (a : ℕ) : ℂ :=
  if h : a < q.val then
    extendedJoinCutoff G i sign ⟨a, h.trans q.isLt⟩
      (show a < p.val from lt_of_lt_of_le h hq) z
  else 0

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The level-`q` lateral gluing of band functions `v j` (one per band) by the
selected cutoffs of the joins `j < q`. -/
noncomputable def innerLateralGlue (G : CoupledFamily A E p ell) (i : ι) (sign : Bool)
    (q : Fin m) (hq : q ≤ p) (v : Fin m → ℂ → ℂ) (z : ℂ) : ℂ :=
  successiveInterpolation (fun a => if h : a < m then v ⟨a, h⟩ z else 0)
    (innerJoinSequence G i sign q hq z) q.val

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The level-`q` gluing on the union of the two root-clipped lateral
domains: the positive representative wherever it is defined. -/
noncomputable def innerFullGlue (G : CoupledFamily A E p ell) (i : ι)
    (q : Fin m) (hq : q ≤ p) (v : Bool → Fin m → ℂ → ℂ) : ℂ → ℂ :=
  lateralGlue (fun sign => coupledDomain (rootClippedGeometry (A.test i).geometry) sign q)
    (fun sign => innerLateralGlue G i sign q hq (v sign))

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The glued level-`q` scale of index `l`. -/
noncomputable def innerFullScale (G : CoupledFamily A E p ell) (i : ι)
    (l q : Fin m) (hq : q ≤ p) : ℂ → ℂ :=
  innerFullGlue G i q hq (fun sign j => ((A.test i).geometry.determination sign j).scale l)

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The glued level-`q` logarithm of index `l`. -/
noncomputable def innerFullLog (G : CoupledFamily A E p ell) (i : ι)
    (l q : Fin m) (hq : q ≤ p) : ℂ → ℂ :=
  innerFullGlue G i q hq (fun sign j => ((A.test i).geometry.determination sign j).logarithm l)

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The area Cauchy correction of the glued level-`q` scale on the cut
`ub < Re z` of the root-clipped level-`q` domain. -/
noncomputable def innerScaleCorrection (G : CoupledFamily A E p ell) (i : ι)
    (l q : Fin m) (hq : q ≤ p) (ub : ℝ) (z : ℂ) : ℂ :=
  (Complex.I / 2) * areaCauchyTransform
    (zeroExtendedPathDefect
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q ∩ {w : ℂ | ub < w.re})
      (innerFullScale G i l q hq)) z

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The corrected level-`q` scale of index `l`. -/
noncomputable def innerProxyScale (G : CoupledFamily A E p ell) (i : ι)
    (l q : Fin m) (hq : q ≤ p) (ub : ℝ) (z : ℂ) : ℂ :=
  innerFullScale G i l q hq z - innerScaleCorrection G i l q hq ub z

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The logarithm of the corrected level-`q` scale of index `q`, lifted near
the glued logarithm. -/
noncomputable def innerProxyLog (G : CoupledFamily A E p ell) (i : ι)
    (q : Fin m) (hq : q ≤ p) (ub : ℝ) : ℂ → ℂ :=
  perturbedLogarithm (innerFullLog G i q q hq) (innerProxyScale G i q q hq ub)

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
