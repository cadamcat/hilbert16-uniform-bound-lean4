import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularAssembly
/-! # Jets carried back from lifted tests

A lifted test passes through the same complex input at its point and keeps the local germ of each listed atom there, so
every independent jet of a listed atom at the point is the same on the original evaluation and on the lifted one. In
particular the transition children and the zero-prefix raws read on a lifted test give those of the original test.
Source: `03-separation.tex:78–112`; `04-calculus.tex:223–241,692–713`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C}

/-- Every independent jet of a listed atom at the point of a lifted test is the jet of the original evaluation.
Source: `04-calculus.tex:225–227,239–241,692–705`. -/
theorem _root_.Hilbert16.Blueprint.ComplexPacketLiftFamily.jet_eq {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (D.plan R).working ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {atoms : List (PacketAtom C)} {points : ι → ℂ} {K : ComplexPathLiftControl}
    (L : ComplexPacketLiftFamily A E atoms points K) (i : ι) (a : PacketAtom C) (ha : a ∈ atoms)
    (hz : points i ∈ a.domain (E i)) (word : List (ComplexDerivativeSlot (n + k))) :
    (a.evaluation (E i)).jet word (points i) = (a.evaluation (L.evaluation i)).jet word (points i) := by
  obtain ⟨r, hr⟩ := (a.evaluation (E i)).sample_representative hz
  obtain ⟨r', hr'⟩ := (a.evaluation (L.evaluation i)).sample_representative (L.domains i a ha)
  rw [hr word, hr' word]
  exact (complexIndependentJet_eventuallyEq (L.germs i a ha r r') word).eq_of_nhds.trans
    (congrArg (complexIndependentJet word (a.function.value r'.representative)) (L.input i).symm)

/-- The raw jets of a listed raw atom at the point of a lifted test are those of the original evaluation. -/
theorem _root_.Hilbert16.Blueprint.ComplexPacketLiftFamily.raw_jet_eq {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (D.plan R).working ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {atoms : List (PacketAtom C)} {points : ι → ℂ} {K : ComplexPathLiftControl}
    (L : ComplexPacketLiftFamily A E atoms points K) (i : ι) (sign : Bool) (α : PacketLabel m)
    (ha : PacketAtom.raw sign α ∈ atoms) (hz : points i ∈ (E i).domain sign α)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((E i).raw sign α).jet word (points i) = ((L.evaluation i).raw sign α).jet word (points i) :=
  L.jet_eq i (.raw sign α) ha hz word

#print axioms Hilbert16.Blueprint.ComplexPacketLiftFamily.jet_eq
#print axioms Hilbert16.Blueprint.ComplexPacketLiftFamily.raw_jet_eq

end Hilbert16.CleanRoom
