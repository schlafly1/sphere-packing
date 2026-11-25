/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
  Statement of the explicit local optimality of the N = 19 packing `P*`.

  Configurations near `P*`, modulo SO(3): triangle `i` has vertex directions
    `vert u w i k = C(w i) Q_i (e_k + u (1,1,1))`,
  where `Q_i` is the rotation of the integer quaternion `quat i` (unnormalized, a positive multiple
  of a rotation), `C(w) = qapply 1 w₀ w₁ w₂` is the unnormalized Cayley rotation, `w 0 = 0` fixes
  the SO(3) gauge, and `u > -1/3` sets the size (edge cosine `c(u) = (3u² + 2u)/(3u² + 2u + 1)`,
  decreasing vertex angle as `u` grows).  The neighborhood is the Euclidean ball
  `∑ᵢ |wᵢ - ŵᵢ|² ≤ R²` with `R = 1.5·10⁻⁴ - 10⁻⁴⁰` in the 54 Cayley coordinates, all `u > -1/3`.

  * `LocalMax` : every packing in the neighborhood has `u ≥ uLow`, where `uLow = û - 10⁻²²`
    (24 digits), so its vertex angle is at most θ(uLow). This is the target theorem.
  * `PointCert` : no packing in the neighborhood has `u = uLow`.
  * `localMax_of_point` (proved): `PointCert → LocalMax`, by concentric nesting.
  * `localMax_triangles` (proved): `LocalMax` in terms of `SphericalTriangle` and `DisjointInteriors`.
-/
module

public import SphereTriangles.Basic
public meta import SphereTriangles.Basic
public import N19Opt.Overlap
public meta import N19Opt.Overlap

@[expose] public section

namespace SphereTriangles
namespace N19Opt

open SphericalTriangle

noncomputable section

/-- The unnormalized rotation of the quaternion `(a, b, c, d)`; it is `(a²+b²+c²+d²)` times a rotation. -/
def qapply (a b c d : ℝ) (x : Vec3) : Vec3 :=
  ![(a*a+b*b-c*c-d*d) * x 0 + 2*(b*c-a*d) * x 1 + 2*(b*d+a*c) * x 2,
    2*(b*c+a*d) * x 0 + (a*a-b*b+c*c-d*d) * x 1 + 2*(c*d-a*b) * x 2,
    2*(b*d-a*c) * x 0 + 2*(c*d+a*b) * x 1 + (a*a-b*b-c*c+d*d) * x 2]

/-- Unnormalized reference vertex `e_k + u (1,1,1)`. -/
def refv (u : ℝ) (k : Fin 3) : Vec3 := fun m => (if m = k then 1 else 0) + u

/-- Integer quaternions of the nineteen triangles of `P*` (scale 10¹⁵). -/
def quat : Fin 19 → Fin 4 → ℤ := ![
  ![800101967025515, 22014334646427, -539842179610117, 260619708667198],
  ![-58101711046469, 800502674578156, -271592089083047, -531090760900806],
  ![-292323801515242, 512375125590665, -42275797858129, 806369197489020],
  ![-549060639247277, -575245557000132, 577357001640466, -185159002583484],
  ![539688261210313, 248717051206651, 584159651298316, -552841668966701],
  ![498514108434923, 310380063600745, 808484109439275, 38747188216860],
  ![-236227484759190, 568352855352586, 529310139403186, 583954093728170],
  ![920526947252424, -60387020333934, 54026854194613, 382184047525739],
  ![763702043545367, -527734031048011, -280026097649562, 244624949245992],
  ![529341762239686, 755825550412017, -240696574851086, -300982050873987],
  ![72112461162529, 904814758056508, -417105026094546, 46189216868157],
  ![729381373399543, 254067450070285, -555587112829776, -307856302534240],
  ![141923263904145, 650343826112402, 674578824571364, -319145898360283],
  ![-630407562871296, 155998997524249, 315703517641773, 691796145114089],
  ![-305266630430621, 726820413499892, 291042933391690, -542068613542733],
  ![657268912237013, -650747307986222, -138482086735234, -354045519402398],
  ![-346676939138614, -182265060027760, 697045788375341, -600601129428473],
  ![-373171361655633, -99598633953838, 921582459690337, -38846067313417],
  ![-101065800631610, 911824547936266, 75006942790691, 390814094240102]]

/-- Center of the neighborhood, numerators at scale 10⁴⁵. -/
def whatZ : Fin 19 → Fin 3 → ℤ := ![![0, 0, 0],
  ![-31783947052824943300854185111095313, 31795747557532270005428318075072985, 73186853052676968993774959575834980],
  ![-53908525709024694004178232252494244, 21600229019675097484822225965229819, 17607717221849056798224555666977398],
  ![-1305400385896389582243302881857313, 18100532206221609146270913726179857, 17952510783602258458740324570178288],
  ![-51760950016914252573685624197879557, 16225122030567037107654141677314442, 70005711336321785213637385798550970],
  ![-70861922946794879409196877755716579, -34167874703521549480999864653522439, 34471601098832509300876125165447525],
  ![-54546284356149656770813713998301375, -31051917274004169847429312808116804, 15088769153293395883126142368045021],
  ![-46024663665888406380271408030765998, -36560164974784178246851951622742045, 17321506713711672042378293584374494],
  ![-33545632054345943279330238929327748, -56941906664256220644811763125123948, 14668048763944039052725494871273631],
  ![-29894225221292908877920317301904218, 35322935585520572327934566095383141, 28995530183710756517649606862744088],
  ![-31784334377867809423554050468866977, 31795556110050904634796859941044356, 73187667322761904496431541708923345],
  ![-233466330029519430958369656203, -926334205598431865861267661411, 377007220527282102784688269355],
  ![-49263528310364501266400795321979709, 7100602603583689720904011122233709, 74286662300970194177241912159083973],
  ![-44365489899529771072890902803265133, -839969692419210689463498926015819, 285479920570971595307575173587278],
  ![-50418094609244375974414606481756047, -7602251794007003318601102211571388, 93288739221334650584292193247990962],
  ![-70861634583229686380838447642978790, -34168413606197423367959065407197595, 34472282011582077056138027203424119],
  ![3702997741007958303640558155078639, 14508621538269781053815552829992715, 26315919068297026136610368225882146],
  ![23941821725670198432445962371642577, 13695540611048553418786554391513866, 39274471883168236182037673572582958],
  ![-69414749567443759461959238936126215, 9793963955463772047192892740293863, 40292137910746196854204577284280983]]

/-- Center of the neighborhood: Cayley coordinates of `P*` relative to `quat`, 45 digits. -/
def what (i : Fin 19) : Vec3 := fun m => (whatZ i m : ℝ) / 10 ^ 45

/-- Vertex direction `k` of triangle `i` for parameters `(u, w)`. -/
def vert (u : ℝ) (w : Fin 19 → Vec3) (i : Fin 19) (k : Fin 3) : Vec3 :=
  qapply 1 (w i 0) (w i 1) (w i 2) (qapply (quat i 0) (quat i 1) (quat i 2) (quat i 3) (refv u k))

/-- Open spherical triangle spanned by three directions. -/
def coneInt (P : Fin 3 → Vec3) : Set Vec3 :=
  {x ∈ UnitSphere | ∀ k : Fin 3, 0 < dot (cross (P (k + 1)) (P (k + 2))) x}

/-- The nineteen triangles of `(u, w)` have pairwise disjoint interiors. -/
def ConfigDisjoint (u : ℝ) (w : Fin 19 → Vec3) : Prop :=
  ∀ i j, i ≠ j → Disjoint (coneInt (vert u w i)) (coneInt (vert u w j))

/-- Squared radius of the neighborhood: `R = 1.5·10⁻⁴ - 10⁻⁴⁰`. -/
def Rsq : ℝ := (15 / 10 ^ 5 - 1 / 10 ^ 40) ^ 2

/-- The neighborhood condition (gauge `w 0 = 0` and the Euclidean ball). -/
def InNbhd (w : Fin 19 → Vec3) : Prop :=
  w 0 = 0 ∧ ∑ i, ((w i 0 - what i 0) ^ 2 + (w i 1 - what i 1) ^ 2 + (w i 2 - what i 2) ^ 2) ≤ Rsq

/-- Certified lower bound for `u`: `û - 10⁻²²` rounded down to 24 digits. -/
def uLow : ℝ := (282855496711863651359103 : ℝ) / 10 ^ 24

/-- **Target theorem.** Every packing in the neighborhood has `u ≥ uLow`. -/
def LocalMax : Prop :=
  ∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w → uLow ≤ u

/-- **Certificate content**: no packing of the neighborhood at the single size `u = uLow`. -/
def PointCert : Prop :=
  ∀ w : Fin 19 → Vec3, InNbhd w → ConfigDisjoint uLow w → False

/-! ### Nesting -/

lemma qapply_add (a b c d t : ℝ) (x y : Vec3) :
    qapply a b c d (fun m => x m + t * y m) =
      fun m => qapply a b c d x m + t * qapply a b c d y m := by
  funext m; fin_cases m <;> simp [qapply] <;> ring

lemma refv_shift (u u' : ℝ) (hu : -1 / 3 < u) (k : Fin 3) :
    refv u' k = fun m => refv u k m +
      (u' - u) / (1 + 3 * u) * (refv u 0 m + refv u 1 m + refv u 2 m) := by
  have h : (1 + 3 * u) ≠ 0 := by linarith
  have key : (u' - u) / (1 + 3 * u) * (1 + 3 * u) = u' - u := div_mul_cancel₀ _ h
  generalize (u' - u) / (1 + 3 * u) = τ at key ⊢
  funext m; fin_cases m <;> fin_cases k <;> simp [refv] <;> linear_combination -key

lemma vert_shift (u u' : ℝ) (hu : -1 / 3 < u) (w : Fin 19 → Vec3) (i : Fin 19) (k : Fin 3) :
    vert u' w i k = fun m => vert u w i k m +
      (u' - u) / (1 + 3 * u) * (vert u w i 0 m + vert u w i 1 m + vert u w i 2 m) := by
  have hs : ∀ (a b c d : ℝ) (x y z : Vec3),
      qapply a b c d (fun m => x m + y m + z m) =
        fun m => qapply a b c d x m + qapply a b c d y m + qapply a b c d z m := by
    intro a b c d x y z; funext m; fin_cases m <;> simp [qapply] <;> ring
  unfold vert
  rw [refv_shift u u' hu k, qapply_add, hs, qapply_add, hs]

/-- Determinant of the unnormalized quaternion rotation. -/
lemma det_qapply (a b c d : ℝ) (x y z : Vec3) :
    det3 (qapply a b c d x) (qapply a b c d y) (qapply a b c d z) =
      (a*a+b*b+c*c+d*d) ^ 3 * det3 x y z := by
  simp [det3, dot, cross, qapply]; ring

lemma det_refv (u : ℝ) : det3 (refv u 0) (refv u 1) (refv u 2) = 1 + 3 * u := by
  simp [det3, dot, cross, refv]; ring

lemma quat_normSq_pos (i : Fin 19) :
    0 < (quat i 0 : ℝ) * quat i 0 + quat i 1 * quat i 1 + quat i 2 * quat i 2 + quat i 3 * quat i 3 := by
  have h : ∀ i : Fin 19, 0 < quat i 0 * quat i 0 + quat i 1 * quat i 1 + quat i 2 * quat i 2 +
      quat i 3 * quat i 3 := by decide +kernel
  exact_mod_cast h i

lemma det_vert_pos (u : ℝ) (hu : -1 / 3 < u) (w : Fin 19 → Vec3) (i : Fin 19) :
    0 < det3 (vert u w i 0) (vert u w i 1) (vert u w i 2) := by
  unfold vert
  rw [det_qapply, det_qapply, det_refv]
  have h1 : 0 < (1:ℝ) * 1 + w i 0 * w i 0 + w i 1 * w i 1 + w i 2 * w i 2 := by
    nlinarith [mul_self_nonneg (w i 0), mul_self_nonneg (w i 1), mul_self_nonneg (w i 2)]
  have h2 := quat_normSq_pos i
  have h3 : 0 < 1 + 3 * u := by linarith
  positivity

/-- Normals of a direction triple against its own directions. -/
lemma dot_cross_dir (P : Fin 3 → Vec3) (j m : Fin 3) :
    dot (cross (P (j + 1)) (P (j + 2))) (P m) = if m = j then det3 (P 0) (P 1) (P 2) else 0 := by
  fin_cases j <;> fin_cases m <;> simp [dot, det3, cross] <;> ring

/-- **Nesting.** Moving every direction towards the centroid shrinks the open triangle. -/
lemma coneInt_subset (P P' : Fin 3 → Vec3) (τ : ℝ) (hτ : 0 ≤ τ)
    (hdet : 0 < det3 (P 0) (P 1) (P 2))
    (hP' : ∀ k, P' k = fun m => P k m + τ * (P 0 m + P 1 m + P 2 m)) :
    coneInt P' ⊆ coneInt P := by
  intro x ⟨hx, hpos⟩
  refine ⟨hx, fun j => ?_⟩
  -- dot of the old normal against the new directions
  have hN : ∀ k, dot (cross (P (j + 1)) (P (j + 2))) (P' k) =
      ((if k = j then 1 else 0) + τ) * det3 (P 0) (P 1) (P 2) := by
    intro k
    have e : dot (cross (P (j + 1)) (P (j + 2))) (P' k) =
        dot (cross (P (j + 1)) (P (j + 2))) (P k) + τ * (dot (cross (P (j + 1)) (P (j + 2))) (P 0)
          + dot (cross (P (j + 1)) (P (j + 2))) (P 1) + dot (cross (P (j + 1)) (P (j + 2))) (P 2)) := by
      rw [hP' k]; simp only [dot]; ring
    rw [e, dot_cross_dir, dot_cross_dir, dot_cross_dir, dot_cross_dir]
    fin_cases j <;> fin_cases k <;> simp <;> ring
  have hdet' : 0 < det3 (P' 0) (P' 1) (P' 2) := by
    have e : det3 (P' 0) (P' 1) (P' 2) = (1 + 3 * τ) * det3 (P 0) (P 1) (P 2) := by
      rw [hP' 0, hP' 1, hP' 2]; simp [det3, dot, cross]; ring
    rw [e]; have : 0 < 1 + 3 * τ := by linarith
    positivity
  have hcr := cramer3_identity (P' 0) (P' 1) (P' 2) (cross (P (j + 1)) (P (j + 2))) x
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have e0 : (0 : Fin 3) + 1 = 1 := rfl
  have e1 : (0 : Fin 3) + 2 = 2 := rfl
  have e2 : (1 : Fin 3) + 1 = 2 := rfl
  have e3 : (1 : Fin 3) + 2 = 0 := rfl
  have e4 : (2 : Fin 3) + 1 = 0 := rfl
  have e5 : (2 : Fin 3) + 2 = 1 := rfl
  rw [e0, e1] at h0; rw [e2, e3] at h1; rw [e4, e5] at h2
  rw [hN 0, hN 1, hN 2] at hcr
  have key : 0 < det3 (P' 0) (P' 1) (P' 2) * dot (cross (P (j + 1)) (P (j + 2))) x := by
    rw [hcr]
    have hD := hdet
    fin_cases j <;> simp <;> nlinarith [mul_pos h0 hD, mul_pos h1 hD, mul_pos h2 hD,
      mul_nonneg (mul_nonneg h0.le hτ) hD.le, mul_nonneg (mul_nonneg h1.le hτ) hD.le,
      mul_nonneg (mul_nonneg h2.le hτ) hD.le]
  exact pos_of_mul_pos_right key hdet'.le

/-- **Reduction.** The point certificate implies the full local maximum statement. -/
theorem localMax_of_point (h : PointCert) : LocalMax := by
  intro u w hu hw hdisj
  by_contra hlt
  push Not at hlt
  have hsub : ∀ i, coneInt (vert uLow w i) ⊆ coneInt (vert u w i) := by
    intro i
    refine coneInt_subset (vert u w i) (vert uLow w i) ((uLow - u) / (1 + 3 * u)) ?_
      (det_vert_pos u hu w i) (fun k => vert_shift u uLow hu w i k)
    have : 0 < 1 + 3 * u := by linarith
    exact div_nonneg (by linarith) this.le
  exact h w hw fun i j hij => (hdisj i j hij).mono (hsub i) (hsub j)

/-- Positive rescaling of the directions does not change the open triangle. -/
lemma openInterior_eq_coneInt (T : SphericalTriangle) (P : Fin 3 → Vec3)
    (hT : ∀ k, ∃ t : ℝ, 0 < t ∧ T.v k = fun m => t * P k m) : T.openInterior = coneInt P := by
  choose t ht hv using hT
  ext x
  simp only [openInterior, coneInt, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  rw [edgeNormal_eq, hv (k + 1), hv (k + 2)]
  have e : dot (cross (fun m => t (k + 1) * P (k + 1) m) (fun m => t (k + 2) * P (k + 2) m)) x =
      (t (k + 1) * t (k + 2)) * dot (cross (P (k + 1)) (P (k + 2))) x := by
    simp [dot, cross]; ring
  rw [e]
  have hp : 0 < t (k + 1) * t (k + 2) := mul_pos (ht _) (ht _)
  constructor
  · intro h; exact pos_of_mul_pos_right h hp.le
  · intro h; exact mul_pos hp h

/-- `LocalMax` restated for spherical triangles with the repo's `DisjointInteriors`. -/
theorem localMax_triangles (h : LocalMax) (u : ℝ) (w : Fin 19 → Vec3) (T : Fin 19 → SphericalTriangle)
    (hu : -1 / 3 < u) (hw : InNbhd w)
    (hT : ∀ i k, ∃ t : ℝ, 0 < t ∧ (T i).v k = fun m => t * vert u w i k m)
    (hdisj : ∀ i j, i ≠ j → DisjointInteriors (T i) (T j)) : uLow ≤ u := by
  refine h u w hu hw fun i j hij => ?_
  have := hdisj i j hij
  rwa [DisjointInteriors, openInterior_eq_coneInt (T i) _ (hT i),
    openInterior_eq_coneInt (T j) _ (hT j)] at this

end

end N19Opt
end SphereTriangles
