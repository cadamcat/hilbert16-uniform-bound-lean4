import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseFlowReference
import Hilbert16.TerminalModels.HolomorphicStableRoom
/-! # Independent slow coordinates for the rectified layer equation -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

abbrev LayerRectifiedParameters (S : LayerSpec) := S.left.count + S.right.count + (S.ordinaryDimension + 1)
abbrev LayerRectifiedArgs (S : LayerSpec) (𝕜 : Type*) := Fin (2 + LayerRectifiedParameters S) → 𝕜

def layerRectifiedParameter {𝕜 : Type*} {p : ℕ} (η : Fin p → 𝕜) (δ : 𝕜) : Fin (p + 1) → 𝕜 :=
  Fin.cons δ η

def layerRectifiedCenter (S : LayerSpec) (η : Space S.ordinaryDimension) :
    Space (LayerRectifiedParameters S) :=
  Fin.append (Fin.append 0 0) (layerRectifiedParameter η 0)

def layerRectifiedPack (S : LayerSpec) {𝕜 : Type*} (t y : 𝕜)
    (E : Fin S.left.count → 𝕜) (H : Fin S.right.count → 𝕜)
    (α : Fin (S.ordinaryDimension + 1) → 𝕜) : LayerRectifiedArgs S 𝕜 :=
  Fin.append ![t, y] (Fin.append (Fin.append E H) α)

def layerRectifiedTime (S : LayerSpec) {𝕜 : Type*} (x : LayerRectifiedArgs S 𝕜) : 𝕜 :=
  x ((0 : Fin 2).castAdd _)
def layerRectifiedState (S : LayerSpec) {𝕜 : Type*} (x : LayerRectifiedArgs S 𝕜) : 𝕜 :=
  x ((1 : Fin 2).castAdd _)
def layerRectifiedLeft (S : LayerSpec) {𝕜 : Type*} (x : LayerRectifiedArgs S 𝕜)
    (j : Fin S.left.count) : 𝕜 := x (((j.castAdd S.right.count).castAdd (S.ordinaryDimension + 1)).natAdd 2)
def layerRectifiedRight (S : LayerSpec) {𝕜 : Type*} (x : LayerRectifiedArgs S 𝕜)
    (j : Fin S.right.count) : 𝕜 := x (((j.natAdd S.left.count).castAdd (S.ordinaryDimension + 1)).natAdd 2)
def layerRectifiedOrdinary (S : LayerSpec) {𝕜 : Type*} (x : LayerRectifiedArgs S 𝕜)
    (j : Fin (S.ordinaryDimension + 1)) : 𝕜 := x ((j.natAdd (S.left.count + S.right.count)).natAdd 2)

def layerRectifiedFlowPoint (S : LayerSpec) {𝕜 : Type*} (x : LayerRectifiedArgs S 𝕜) :
    Fin (S.ordinaryDimension + 3) → 𝕜 :=
  Fin.cons (layerRectifiedTime S x) (Fin.cons (layerRectifiedState S x) (layerRectifiedOrdinary S x))

theorem layerRectifiedFlowPoint_analytic (S : LayerSpec) (x : LayerRectifiedArgs S ℂ) :
    AnalyticAt ℂ (layerRectifiedFlowPoint S) x := by
  have hp (j : Fin (2 + LayerRectifiedParameters S)) :
      AnalyticAt ℂ (fun x : LayerRectifiedArgs S ℂ => x j) x :=
    (ContinuousLinearMap.proj j : LayerRectifiedArgs S ℂ →L[ℂ] ℂ).analyticAt x
  apply AnalyticAt.pi
  intro j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · exact hp _
  · exact hp _
  · exact hp _

theorem layerRectifiedFlowPoint_real (S : LayerSpec) (x : LayerRectifiedArgs S ℝ) :
    layerRectifiedFlowPoint S (complexify x) = complexify (layerRectifiedFlowPoint S x) := by
  ext j
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun j => rfl) j) j

theorem layerRectifiedFlowPoint_pack (S : LayerSpec) {𝕜 : Type*} (t y : 𝕜)
    (E : Fin S.left.count → 𝕜) (H : Fin S.right.count → 𝕜)
    (α : Fin (S.ordinaryDimension + 1) → 𝕜) :
    layerRectifiedFlowPoint S (layerRectifiedPack S t y E H α) = Fin.cons t (Fin.cons y α) := by
  ext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
    simp [layerRectifiedFlowPoint, layerRectifiedPack, layerRectifiedTime,
      layerRectifiedState, layerRectifiedOrdinary]

def layerRectifiedOldTime (S : LayerSpec) {𝕜 : Type*} [CommRing 𝕜]
    (x : LayerRectifiedArgs S 𝕜) : 𝕜 :=
  layerRectifiedOrdinary S x 0 + (1 - 2 * layerRectifiedOrdinary S x 0) * layerRectifiedTime S x

def layerRectifiedArgument (S : LayerSpec) (V : ComplexSpace (S.ordinaryDimension + 3) → ℂ)
    (x : LayerRectifiedArgs S ℂ) : ComplexSpace (1 + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => layerRectifiedOldTime S x)
    (layerRectifiedLeft S x)) (layerRectifiedRight S x))
    (fun _ : Fin 1 => V (layerRectifiedFlowPoint S x) + (S.base.stateCenter : ℂ)))
    (fun j => layerRectifiedOrdinary S x j.succ)

theorem layerRectifiedArgument_analytic (S : LayerSpec)
    {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} {x : LayerRectifiedArgs S ℂ}
    (hV : AnalyticAt ℂ V (layerRectifiedFlowPoint S x)) :
    AnalyticAt ℂ (layerRectifiedArgument S V) x := by
  have hp (j : Fin (2 + LayerRectifiedParameters S)) :
      AnalyticAt ℂ (fun x : LayerRectifiedArgs S ℂ => x j) x :=
    (ContinuousLinearMap.proj j : LayerRectifiedArgs S ℂ →L[ℂ] ℂ).analyticAt x
  have ht : AnalyticAt ℂ (layerRectifiedOldTime S) x :=
    (hp _).add ((analyticAt_const.sub (analyticAt_const.mul (hp _))).mul (hp _))
  have hz : AnalyticAt ℂ (fun x => V (layerRectifiedFlowPoint S x) + (S.base.stateCenter : ℂ)) x :=
    (hV.comp (layerRectifiedFlowPoint_analytic S x)).add analyticAt_const
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [layerRectifiedArgument, Fin.append_left] using ht
        · simpa only [layerRectifiedArgument, Fin.append_left, Fin.append_right] using! hp _
      · simpa only [layerRectifiedArgument, Fin.append_left, Fin.append_right] using! hp _
    · simpa only [layerRectifiedArgument, Fin.append_left, Fin.append_right] using hz
  · simpa only [layerRectifiedArgument, Fin.append_right] using! hp _

theorem layerRectifiedArgument_zero (S : LayerSpec)
    (V : ComplexSpace (S.ordinaryDimension + 3) → ℂ) (t y : ℂ)
    (α : ComplexSpace (S.ordinaryDimension + 1)) :
    layerRectifiedArgument S V (layerRectifiedPack S t y 0 0 α) =
      Fin.append (Fin.append (Fin.append (Fin.append
        (fun _ : Fin 1 => α 0 + (1 - 2 * α 0) * t) 0) 0)
        (fun _ : Fin 1 => V (Fin.cons t (Fin.cons y α)) + (S.base.stateCenter : ℂ)))
        (fun j => α j.succ) := by
  have hE : layerRectifiedLeft S (layerRectifiedPack S t y 0 0 α) = 0 := by
    ext i; simp [layerRectifiedLeft, layerRectifiedPack]
  have hH : layerRectifiedRight S (layerRectifiedPack S t y 0 0 α) = 0 := by
    ext i; simp [layerRectifiedRight, layerRectifiedPack]
  have hα : layerRectifiedOrdinary S (layerRectifiedPack S t y 0 0 α) = α := by
    ext i; simp [layerRectifiedOrdinary, layerRectifiedPack]
  unfold layerRectifiedArgument
  rw [hE, hH, layerRectifiedFlowPoint_pack]
  unfold layerRectifiedOldTime
  rw [hα]
  simp only [layerRectifiedTime, layerRectifiedPack, Fin.append_left, Matrix.cons_val_zero]

end Hilbert16.RawPackets
