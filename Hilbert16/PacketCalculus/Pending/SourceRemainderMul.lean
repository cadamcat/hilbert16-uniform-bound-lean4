import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.SourceNonterminalProductBound
import Hilbert16.PacketCalculus.Pending.SourceTerminalProductBound
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.SourceRemainders
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Multiplication of actual recursive source remainder controls -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:291–309.
Take the two band-specific product bounds with Cf/Cg. Concatenate their
threshold comparisons and add the two nonnegative constants. Forward each
band's bound using its subthreshold readiness and enlarge its constant by
the other nonnegative constant. Preserve comparison-expression provenance.
No source occurrence or preparation is changed.
-/
/-- Multiplication preserves controls at every actual recursive source tuple
on the original fixed polynomial preparation.
Source: 04-calculus.tex:291–309. -/
theorem polySourceRemainderControl_mul
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) (f g : PacketPolynomial s)
    (Cf : PolySourceRemainderControl A p hsrc A_base E_base B_base f)
    (Cg : PolySourceRemainderControl A p hsrc A_base E_base B_base g) :
    Nonempty (PolySourceRemainderControl A p hsrc A_base E_base B_base (.mul f g)) := by
  obtain ⟨Hn, Dn, hDn, hEn, hn⟩ :=
    polySourceNonterminalProduct_bound A p hsrc A_base E_base B_base K hG hside f g Cf Cg
  obtain ⟨Ht, Dt, hDt, hEt, ht⟩ :=
    polySourceTerminalProduct_bound A p hsrc A_base E_base B_base f g Cf Cg
  let H : RateThreshold m := ⟨Hn.comparisons ++ Ht.comparisons⟩
  let D : ℝ := Dn + Dt
  refine ⟨{
    threshold := H
    constant := D
    constant_nonnegative := ?_
    exponents := ?_
    nonterminal := ?_
    terminal := ?_ }⟩
  · exact add_nonneg hDn hDt
  · intro e he
    change e ∈ Hn.comparisons ++ Ht.comparisons at he
    rcases List.mem_append.mp he with he | he
    · exact hEn e he
    · exact hEt e he
  · intro t ht' hj α M hmul i word hw z hz hbase hready
    have hreadyN : Hn.Ready (A_base.test i).path z.re := by
      intro e he
      exact hready e (List.mem_append_left _ he)
    have hbound := hn t ht' hj α M hmul i word hw z hz hbase hreadyN
    calc
      ‖polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht' hj
          (.mul f g) α M hmul word z‖ ≤
          Dn * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := hbound
      _ ≤ D * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        dsimp [D]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDt)
          (le_of_lt (Real.exp_pos _))
  · intro t ht' hlast α M hmul i word hw z hz hbase hready
    have hreadyT : Ht.Ready (A_base.test i).path z.re := by
      intro e he
      exact hready e (List.mem_append_right _ he)
    have hbound := ht t ht' hlast α M hmul i word hw z hz hbase hreadyT
    calc
      ‖polySourceTerminalRemainderJet A p hsrc (E_base i) t ht' hlast
          (.mul f g) α M hmul word z‖ ≤
          Dt * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := hbound
      _ ≤ D * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        dsimp [D]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hDn)
          (le_of_lt (Real.exp_pos _))

end Hilbert16.PacketCalculus.SourceAlgebra
