import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
/-! # The exact monomial inventory on the selected lower member

The physical reanchoring and the zero section introduce no new
stored slots. The remembered monomials before the lower suffix
are therefore identical, and every charge in the suffix is the
selected original charge. Source:
`05-elimination.tex:264–281,419–423,636–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Factors
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k : ℕ} (F : FlagSignature m k)
    {ps qs : List Instruction}

/-- Appending an instruction to equal stored monomial tables
preserves the equality. -/
theorem named_append_congr (same : named m ps = named m qs) (t : List Instruction) :
    named m (ps ++ t) = named m (qs ++ t) := by
  rw [named_append,named_append,same]

/-- Instructions with no scalar store leave the remembered
monomial table unchanged. -/
theorem named_append_nonstores (t : List Instruction)
    (keep : ∀ i ∈ t, ∀ known : ℕ → Option (Space m), remember known i = known) :
    named m (ps ++ t) = named m ps := by
  rw [named_append]
  induction t with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldl_cons,keep i List.mem_cons_self _]
    exact ih fun j hj => keep j (List.mem_cons_of_mem _ hj)

/-- The charge of an actual instruction depends only on the
current stored monomial table. -/
theorem charge_eq_of_named (same : named m ps = named m qs) (i : Instruction) :
    charge F ps i = charge F qs i := by
  cases i <;> try rfl
  case absorb f =>
    rename_i count n M K
    by_cases h : M = m
    · subst M
      simp only [charge,dif_pos rfl,PacketFormula.exposed,same,dif_pos True.intro]
    · simp [charge,h]


/-- Equal tables identify every actual store charge in a literal
suffix. -/
theorem scan_eq_of_named (same : named m ps = named m qs) (t : List Instruction) :
    scan F ps t = scan F qs t := by
  induction t generalizing ps qs with
  | nil => rfl
  | cons i rest ih =>
    simp only [scan,charge_eq_of_named F same i,ih (named_append_congr same [i])]

/-- Equal tables identify the full grouped monomial inventory. -/
theorem inventory_eq_of_named (same : named m ps = named m qs) (t : List (Change m k)) :
    inventory F ps t = inventory F qs t := by
  induction t generalizing ps qs with
  | nil => rfl
  | cons c rest ih =>
    simp only [inventory,change,scan_eq_of_named F same c.instructions,ih (named_append_congr same c.instructions)]

#print axioms named_append_nonstores
#print axioms inventory_eq_of_named

end Hilbert16.CleanRoom.Factors

namespace Hilbert16.CleanRoom.InductionCases
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Z J E : Endpoint source} {i : Fin (X.d+1)} {p : ℕ} {j : Fin (Z.d+1)} {l : ℕ}
  {idx : ℕ → ℕ} {w : ℕ → ℝ} {C : Segment Z J E}
  {Start : ∀ {U V : Endpoint source}, Retention U V → Prop} (R : ProjectedPhysicalMemberWith C Start i p j l idx w)

/-- The selected physical reanchoring preserves the original
scalar-store table of the lower start. -/
theorem ProjectedPhysicalMemberWith.named_eq :
    Factors.named J.m R.lower.instructions = Factors.named J.m J.instructions := by
  obtain ⟨U,K,before,sec,S,tail,steps,only,sameFields,ambientSteps,_⟩ := R.parent
  rw [R.zeroSection.2.2.2.2,ambientSteps,steps,sec.2.2.2.2]
  rw [List.append_assoc,List.append_assoc]
  have first : Factors.named J.m (U.instructions ++ ([.select,.select,.adjust] ++ [.restrict R.lower.n])) =
      Factors.named J.m U.instructions := by
    apply Factors.named_append_nonstores
    intro i hi
    simp at hi
    rcases hi with rfl | rfl | rfl
    all_goals intro known; rfl
  have second : Factors.named J.m (U.instructions ++ ([.restrict K.n] ++ tail)) =
      Factors.named J.m U.instructions := by
    apply Factors.named_append_nonstores
    intro i hi known
    rw [List.singleton_append] at hi
    rcases List.mem_cons.mp hi with rfl | h
    · rfl
    · rw [only i h]
      rfl
  exact first.trans second.symm

/-- The selected physical reanchoring of a literal member preserves the
original scalar-store table of the lower start. -/
theorem ProjectedPhysicalMember.named_eq (M : ProjectedPhysicalMember C i p j l idx w) :
    Factors.named J.m M.lower.instructions = Factors.named J.m J.instructions :=
  ProjectedPhysicalMemberWith.named_eq M

#print axioms ProjectedPhysicalMemberWith.named_eq
#print axioms ProjectedPhysicalMember.named_eq

namespace PromotionCall

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Q : PromotionCall origin} {J E : Endpoint origin.prepared} {C : Segment Q.Z J E}
  {Start : ∀ {U V : Endpoint origin.prepared}, Retention U V → Prop} (R : Q.PhysicalMemberReplay C Start)

set_option backward.isDefEq.respectTransparency false in
theorem PhysicalMemberReplay.named_eq :
    Factors.named J.m R.lower.instructions = Factors.named J.m J.instructions := ProjectedPhysicalMemberWith.named_eq R

#print axioms PhysicalMemberReplay.named_eq

end PromotionCall
end Hilbert16.CleanRoom.InductionCases
