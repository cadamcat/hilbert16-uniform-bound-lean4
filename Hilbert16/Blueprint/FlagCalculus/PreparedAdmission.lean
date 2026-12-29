import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
/-! # Literal admission at a longer backstep -/

noncomputable section

namespace Hilbert16.Blueprint

section PreparedAdmission

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {ι : Type}
  {R : PacketRequest m n k b}

private theorem fitsLonger (R : PacketRequest m n k b) {reserve : ℝ} (nonnegative : 0 ≤ reserve) :
    R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)) :=
  ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
    fun _ h => h, Set.Subset.rfl, le_rfl, le_rfl, le_add_of_nonneg_right nonnegative,
    Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩

/-- The selected reference is admitted under the same law at the longer
request. Reading it at the shorter backstep cuts each test on the left.
Source: 02-flags.tex:288–322,366–387; 03-separation.tex:91–112,142–147;
04-calculus.tex:34–57,795–812. -/
structure PreparedBeforeData (admission : ∀ {W : PacketRequest m n k b}, ControlledPacketTests F b W ι → Prop)
    (A : ControlledPacketTests F b R ι) (reserve : ℝ) (nonnegative : 0 ≤ reserve) where
  reference : ControlledPacketTests F b (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)) ι
  admitted : admission reference
  reads : ∀ i, A.test i = (reference.test i).weaken (fitsLonger R nonnegative)

/-- The reading family is the literal left restriction of an admitted
family at the request with its prescribed longer backstep. -/
def PreparedBefore (admission : ∀ {W : PacketRequest m n k b}, ControlledPacketTests F b W ι → Prop)
    (A : ControlledPacketTests F b R ι) (reserve : ℝ) : Prop :=
  ∃ nonnegative : 0 ≤ reserve, Nonempty (PreparedBeforeData admission A reserve nonnegative)

theorem PreparedBefore.ofLiteral {admission : ∀ {W : PacketRequest m n k b}, ControlledPacketTests F b W ι → Prop}
    {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (B : ControlledPacketTests F b
      (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)) ι)
    (admitted : admission B)
    (fit : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))) :
    PreparedBefore admission (B.weaken fit rfl) reserve :=
  ⟨nonnegative, ⟨⟨B, admitted, fun _ => rfl⟩⟩⟩

end PreparedAdmission

end Hilbert16.Blueprint
