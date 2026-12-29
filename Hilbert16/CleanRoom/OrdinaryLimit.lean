import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.CleanRoom.BoundedCut
import Hilbert16.CleanRoom.Calculus.RealOrdinaryLimits
import Hilbert16.CleanRoom.RealLeading
/-! # The real ordinary limit of each positive calculated scalar -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- Obtain the real analytic representative of both signed zero
coefficients and all the convergence estimates on its calculated
datum. Source: `04-calculus.tex:197–205,561–586`. -/
theorem limit_of_positive (P : RealPacketField T F n b)
    (law : ComplexDatumLaw P.core) (pos : P.Positive) :
    Nonempty (OrdinaryPacketLimit P) := by
  obtain ⟨f,analytic,coeff⟩ :=
    real_zero_coefficient P law.choose.regime pos (realLeadingSeparation law.choose)
  exact ⟨realOrdinaryLimit P law.choose pos f analytic coeff⟩

/-- The boundedness clause is a consequence of the actual
calculated core and its real identity. No positivity hypothesis
on either operand is used here. Source: `04-calculus.tex:607–615`. -/
theorem Calculation.done_of_core {s : ℕ} (X : Fin (s + 1) → PacketCore T F n b)
    (A : PacketRegimeWitness (X 0))
    (v : Space (n + k) → ℝ) (spec : PacketCore T F n b → Prop)
    {Z : PacketCore T F n b} (cut : PacketRestriction (X 0) Z)
    (inside : ∀ i, Inside (X i) Z.ordinaryDomain Z.freeDomain)
    (record : JointGrowth.RecordedAppend X Z inside)
    (value : ∀ x ∈ Z.realDomain, Z.realFunction x = (v x : ℂ))
    (rule : spec Z) : Done X A v spec Z := by
  have law : ComplexDatumLaw Z := by simpa only [Fin.snoc_last] using record.1.complex (Fin.last (s + 1))
  let R := realize Z law (fun x hx => by rw [value x hx, Complex.ofReal_im])
  have eq : EqOn R.value v R.core.realDomain := fun x hx =>
    (congrArg Complex.re (value x hx)).trans (Complex.ofReal_re _)
  exact ⟨cut, ⟨inside, record⟩, value,
    positive_on_cut (A := A) (P := R) cut eq (realLeadingSeparation law.choose), rule⟩

end Hilbert16.CleanRoom
