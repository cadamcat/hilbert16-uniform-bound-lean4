import Hilbert16.CleanRoom.TargetTuple
import Hilbert16.CleanRoom.TargetProduct
/-! # The real product of the analytic operation before its packet is formed -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Target

/-- All arguments use one smaller ordinary ball and a common
open free domain. The product is cofinal for each operand and
the context, including targets selected after the product.
Source: `04-calculus.tex:197–209,223–241,623–652`. -/
theorem analytic_product (C : PacketCore T F n b) (Y : Fin s → RealPacketField T F n b)
    (U : Set (ComplexSpace s)) (op : IsOpen U)
    (agree : Compatible C (fun i => (Y i).core))
    (laws : ∀ i, ComplexDatumLaw (Y i).core) (pos : ∀ i, (Y i).Positive)
    (atBase : Calculation.ordinaryTuple (fun i => (Y i).core) b ∈ U) :
    ∃ (r : ℝ) (W : Set (Space k)), 0 < r ∧ FreeTails C W ∧
      (∀ i, FreeTails (Y i).core W) ∧
      Inside C (ball b r) W ∧ (∀ i, Inside (Y i).core (ball b r) W) ∧
      productSet (ball b r) W ⊆ region C Y U := by
  obtain ⟨r,hr,test⟩ := analytic_box C Y U op agree laws pos atBase
  obtain ⟨W,openW,tail,domain⟩ :=
    open_product (C := C) _ (region_open C Y U op) hr (@test)
  have small := half_pos hr
  refine ⟨r/2,W,small,tail,?_,⟨isOpen_ball,mem_ball_self small,openW,
    fun _ hx => (domain hx).1⟩,
    fun i => ⟨isOpen_ball,mem_ball_self small,openW,fun _ hx => (domain hx).2.1 i⟩,domain⟩
  intro i R A
  exact tail (PacketTargets.ofRestriction (agree i) R.refines_refl A)

end Target

namespace RawStack

variable {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

end RawStack
end Hilbert16.CleanRoom
