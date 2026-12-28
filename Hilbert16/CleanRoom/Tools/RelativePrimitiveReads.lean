import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.JointRelative
import Hilbert16.CleanRoom.PrimitiveProjection
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.RelativePrimitiveArrays
import Hilbert16.Retest.FlagInsertion
/-! # The common real readings of two primitive tests

Both tests read the same original independent primitive arguments.
On the admitted common room of their relative projection these
argument values therefore agree. Only the selected references of
the two actual charts enter the near comparison. Source:
`04-calculus.tex:1107–1137`, `11-counting.tex:881–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.FlagSequences
open scoped Topology

variable {Tag T₁ T₂ : Type} {m n k m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
  {F : FlagSignature m k} {b : Space n} {F₁ : FlagSignature m₁ k₁} {b₁ : Space n₁}
  {F₂ : FlagSignature m₂ k₂} {b₂ : Space n₂} {C : RealFlagCoordinates F n b}

/-- The independent ordinary and free real chart is open. -/
theorem realFlagDomain_open (C : RealFlagCoordinates F n b) : IsOpen C.domain := by
  change IsOpen ({x : Space (n+k) | (fun j => x (Fin.castAdd k j)) ∈ C.ordinaryDomain} ∩
    {x : Space (n+k) | (fun j => x (Fin.natAdd n j)) ∈ C.freeDomain})
  exact (C.ordinary_open.preimage (continuous_pi fun j => continuous_apply _)).inter
    (C.free_open.preimage (continuous_pi fun j => continuous_apply _))

/-- The coordinate projection of two independent real charts is
continuous on the entire input space. -/
theorem project_continuous (π : Space (n₂+k₂) → Space (n₁+k₁))
    (ord : Fin n₁ ↪ Fin n₂) (free : Fin k₁ ↪o Fin k₂)
    (projection : ∀ x, π x = Fin.append (fun j => x (Fin.castAdd k₂ (ord j)))
      (fun j => x (Fin.natAdd n₂ (free j)))) : Continuous π := by
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left i =>
    have eq : (fun x => π x (Fin.castAdd k₁ i)) = fun x => x (Fin.castAdd k₂ (ord i)) :=
      funext fun x => (congrFun (projection x) _).trans (Fin.append_left _ _ _)
    rw [eq]
    exact continuous_apply _
  | right i =>
    have eq : (fun x => π x (Fin.natAdd n₁ i)) = fun x => x (Fin.natAdd n₂ (free i)) :=
      funext fun x => (congrFun (projection x) _).trans (Fin.append_right _ _ _)
    rw [eq]
    exact continuous_apply _

variable (D₁ : RealFlagCoordinates F₁ n₁ b₁) (D₂ : RealFlagCoordinates F₂ n₂ b₂)
  (node₁ : Fin m ↪o Fin m₁) (node₂ : Fin m ↪o Fin m₂) (node : Fin m₁ ↪o Fin m₂)
  (free₁ : Fin k ↪o Fin k₁) (free₂ : Fin k ↪o Fin k₂) (free : Fin k₁ ↪o Fin k₂)
  (ord₁ : Fin n ↪ Fin n₁) (ord₂ : Fin n ↪ Fin n₂) (ord : Fin n₁ ↪ Fin n₂)
  (π₁ : Space (n₁+k₁) → Space (n+k)) (π₂ : Space (n₂+k₂) → Space (n+k))
  (π : Space (n₂+k₂) → Space (n₁+k₁))
  (proj₁ : ComplexSpace (n₁+k₁) → ComplexSpace (n+k))
  (proj₂ : ComplexSpace (n₂+k₂) → ComplexSpace (n+k))
  (erase₁ : Fin (m+1) → T₁ → FlagLift F) (erase₂ : Fin (m+1) → T₂ → FlagLift F)
  (oldClock newClock : ℕ → ℕ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The exact comparison of one primitive leaf of the two actual
root tests. The selected common room contains the actual reference
sequence eventually; the formal extraction composes separately. -/
theorem relative_primitive_of_root_tests
    {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    (input : PrimitiveFlagMap model C) (word : List (Fin a))
    (Q : PacketCore Tag F n b) (w : Occurrences Tag (.primitive model input word))
    (Q₁ : PacketCore T₁ F₁ n₁ b₁) (Q₂ : PacketCore T₂ F₂ n₂ b₂)
    (result₁ : Presented T₁ D₁) (result₂ : Presented T₂ D₂)
    (old : rebuild D₁ node₁ free₁ ord₁ π₁ proj₁ erase₁ (.primitive model input word) Q w Q₁ result₁)
    (new : rebuild D₂ node₂ free₂ ord₂ π₂ proj₂ erase₂ (.primitive model input word) Q w Q₂ result₂)
    (nodeComp : ∀ i, node (node₁ i) = node₂ i) (ordComp : ∀ i, ord (ord₁ i) = ord₂ i)
    (comp : ∀ x, π₁ (π x) = π₂ x)
    (projection : ∀ x, π x = Fin.append (fun j => x (Fin.castAdd k₂ (ord j)))
      (fun j => x (Fin.natAdd n₂ (free j))))
    (kept : ∀ i, node (F₁.freeNode i) = F₂.freeNode (free i)) (base : b₂ ∘ ord = b₁)
    (oldStrict : StrictMono oldClock) (newStrict : StrictMono newClock)
    (references : ∀ᶠ q in atTop, D₂.reference (newClock q) ∈ Q₂.realDomain)
    (admitted : ∀ᶠ q in atTop, π (D₂.reference (newClock q)) ∈ D₁.domain)
    (near : Tendsto (fun q => dist (π (D₂.reference (newClock q))) (D₁.reference (oldClock q))) atTop (𝓝 0)) :
    relativeRebuild D₂ node free ord π oldClock newClock result₁.1 Q₁ result₁.2 Q₂ result₂ := by
  obtain ⟨occ₁,input₁,law₁,w₁,eq₁,table₁,frame₁,dom₁,⟨maps₁,args₁⟩,real₁,possible₁,_⟩ := old
  obtain ⟨occ₂,input₂,law₂,w₂,eq₂,table₂,frame₂,dom₂,⟨maps₂,args₂⟩,real₂,possible₂,_⟩ := new
  obtain ⟨ok₁,e₁,s₁,fit₁⟩ := possible₁
  obtain ⟨ok₂,e₂,s₂,fit₂⟩ := possible₂
  have new₁ : w.table.Realized input₁ word Q₁ := by
    rw [← table₁]
    exact real₁.realized
  have new₂ : w.table.Realized input₂ word Q₂ := by
    rw [← table₂]
    exact real₂.realized
  have arrays₁ := passiveOccurrenceArrays_of_root_fit fit₁ occ₁.realized new₁
  have arrays₂ := passiveOccurrenceArrays_of_root_fit fit₂ occ₂.realized new₂
  have arrays := PassiveOccurrenceArrays.of_common_root node₁ node node₂ ord₁ ord ord₂ nodeComp ordComp base arrays₁ arrays₂
  have roomOpen : IsOpen (relativeRoom D₁ Q₂.realDomain π) :=
    Q₂.realDomain_open.inter ((realFlagDomain_open D₁).preimage (project_continuous π ord free projection))
  have args : EqOn input₂.arguments (input₁.arguments ∘ π) (relativeRoom D₁ Q₂.realDomain π) := by
    intro x hx
    exact (args₂ (dom₂ hx.1)).trans ((congrArg input.arguments (comp x).symm).trans (args₁ hx.2).symm)
  have read : RelativePrimitiveRead input₁ input₂ node free ord π oldClock newClock Q₁ Q₂ :=
    ⟨⟨dom₂,roomOpen,oldStrict,newStrict,references.and admitted,near,args⟩,projection,kept,base,arrays⟩
  subst result₁ result₂
  exact ⟨input₂,w₂,rfl,table₂.trans table₁.symm,frame₂,real₁,real₂,read⟩

#print axioms realFlagDomain_open
#print axioms project_continuous
#print axioms relative_primitive_of_root_tests

end Hilbert16.CleanRoom.Joint
