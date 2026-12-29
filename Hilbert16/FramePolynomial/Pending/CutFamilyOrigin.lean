import Hilbert16.FramePolynomial.CutFamilyOrigin
/-!
# Joint witnesses on a seeded family after finite source cuts

Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:95–127,407–429.
-/

noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Apply L.estimates at the actual cut of Q R, retaining its
actual base B, all growth identities and the context cutoff-lift identity.
The canonical request supplies the polynomial/background refinements and
both side bounds. Apply frameNumericalJointPreparation_exists to this SAME
B and family, then package that preparation with the original source data. -/
/-- A seeded planned family has an actual polynomial origin at the cut request.
The joint re-evaluation and its quantitative preparation are selected once for
that family; no equality of its recipe targets with the re-evaluations is assumed.
Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:95–127,407–429. -/
theorem framePolyCutFamilyOrigin_exists {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (R O : PacketRequest m n k b)
    (hPO : (prepare (frameContextSourceRequest C (frameJointRequest A p (fun e => L.growthBound (index e))
      L.contextGrowthBound R))).Refines O)
    (hRO : R.Refines O) (hplanned : ∃ R₀, O = (D.plan R₀).working)
    {κ : Type} (T : ControlledPacketTests F b O κ)
    (E : ∀ i, PacketEvaluation C (T.test i))
    (E₀ : ∀ e x i, PacketEvaluation (Src ((SeedRecipe.withContext
      (SeedRecipe.context Src prepare refines L.contextSource) L.recipe
      (framePolyCanonicalFamilyIndex index e)).source x)).core (T.test i))
    (hgood : ∀ e x i, (Src ((SeedRecipe.withContext
      (SeedRecipe.context Src prepare refines L.contextSource) L.recipe
      (framePolyCanonicalFamilyIndex index e)).source x)).Good O (T.test i) (E₀ e x i))
    (hE₀ : ∀ e x i sign j, (E₀ e x i).lift sign j = (E i).lift sign j) :
    Nonempty (FramePolyCutFamilyOrigin D Src prepare refines W L
      A index hindex p R (frameContextSourceRequest C (frameJointRequest A p (fun e => L.growthBound (index e))
        L.contextGrowthBound R)) O hPO hRO T E E₀ hE₀) := by
  have hcut := frameContextSourceRequest_refines C
    (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R)
  have hsrc := (frameJointRequest_refines_source A p (fun e => L.growthBound (index e))
    L.contextGrowthBound R).trans hcut
  have hbg := (frameJointRequest_refines_background A p (fun e => L.growthBound (index e))
    L.contextGrowthBound R).trans hcut
  have hXO := (refines (frameContextSourceRequest C (frameJointRequest A p (fun e => L.growthBound (index e))
    L.contextGrowthBound R))).trans hPO
  obtain ⟨hside, hbgside⟩ := frameJointRequest_side A p (fun e => L.growthBound (index e))
    L.contextGrowthBound R O (hcut.trans hXO)
  obtain ⟨B, hBgrowth, hBcutoffs⟩ := L.estimates (s + 1) (framePolyCanonicalFamilyIndex index)
    (frameContextSourceRequest C (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
    O hPO hplanned κ T E E₀ hgood hE₀
  obtain ⟨P⟩ := frameNumericalJointPreparation_exists A p R
    (frameContextSourceRequest C (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R)) O
    hsrc hXO hRO T
    (fun e => Option.elim (framePolyCanonicalFamilyIndex index e) (FrameAtom.context C) W)
    (framePolyCanonicalFamilySeed D Src prepare refines W L index
      (frameContextSourceRequest C (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
      O hPO T E E₀ hE₀)
    B 0 rfl Fin.succ hindex
    (fun e i sign j => Eq.trans
      (SeedRecipe.target_lifts (SeedRecipe.withContext
        (SeedRecipe.context Src prepare refines L.contextSource) L.recipe
        (framePolyCanonicalFamilyIndex index e))
        (frameContextSourceRequest C (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
        O hPO (T.test i) (E i) (fun x => E₀ e x i) (fun x => hE₀ e x i) sign j)
      (Eq.symm (SeedRecipe.target_lifts (SeedRecipe.withContext
        (SeedRecipe.context Src prepare refines L.contextSource) L.recipe
        (framePolyCanonicalFamilyIndex index 0))
        (frameContextSourceRequest C (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
        O hPO (T.test i) (E i) (fun x => E₀ 0 x i) (fun x => hE₀ 0 x i) sign j)))
    hbg (fun e => L.growthBound (index e)) (fun e => hBgrowth e.succ)
    L.contextGrowthBound (hBgrowth 0) hside hbgside
  exact ⟨⟨rfl, hsrc, hgood, B, hBgrowth, hBcutoffs 0 rfl, P⟩⟩

end Hilbert16.FramePolynomial
