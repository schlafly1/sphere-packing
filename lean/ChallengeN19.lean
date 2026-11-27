/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Real.Basic
public meta import Mathlib.Data.Real.Basic
public import Mathlib.Data.Real.Sqrt
public meta import Mathlib.Data.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public meta import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public meta import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public meta import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Nineteen equilateral triangles: a packing better than the icosahedron minus a face,
# and an isolated strict local maximum in an explicit collar

A configuration of nineteen congruent equilateral spherical triangles is recorded by a size
parameter `u > -1/3` and Cayley coordinates `w : Fin 19 → ℝ³`. Triangle `i` has unnormalized
vertex directions

`vert u w i k = C(w i) Qᵢ (e_k + u (1,1,1))`,

where `Qᵢ` is the unnormalized rotation of the integer quaternion `quat i` (scale `10¹⁵`) and
`C(w)` is the unnormalized Cayley rotation `qapply 1 w₀ w₁ w₂`. The edge cosine is
`c(u) = (2u + 3u²)/(1 + 2u + 3u²)`; larger `u` means a smaller vertex angle
`θ(u) = arccos(c(u)/(1+c(u)))`. The gauge `w 0 = 0` fixes the `SO(3)` ambiguity.

The **collar** (`InNbhd`) is the closed Euclidean ball of radius `R = 1.5·10⁻⁴ - 10⁻⁴⁰` about
the reference point `what` (Cayley coordinates of the best known packing `P*`, 45 digits),
together with that gauge. A pair `(u, w)` is a packing of the collar when `-1/3 < u`, `InNbhd w`,
and the nineteen open triangles have pairwise disjoint interiors (`ConfigDisjoint`).

The theorems below are proved in the library `N19Opt` (standard axioms only; no `native_decide`).
They do not address packings outside the collar. Global optimality of nineteen triangles is
conjectural.

* `n19opt_beats_ico`: an explicit packing of nineteen congruent equilateral triangles with edge
  cosine `cFeas < 1/√5` and vertex angle greater than `72° = 2π/5`. The decimal
  `θ ≈ 72.0289377397°` is a numerical conversion of the Lean angle, not a Lean decimal theorem.
* `collar_optimum` and `collar_inf`: every packing of the collar has `u ≥ uLow`, and an explicit
  packing `(uFeas, wF)` of the collar attains a size with `0 < uFeas - uLow < 5·10⁻²¹`.
* `collar_localized`: every packing of the collar with `u ≤ uStar` (the 24-digit ceiling of
  `uFeas`) lies within distance `ρ = 1.2·10⁻⁹` of `what`.
* `collar_strict_max` and `collar_isolated`: there is a packing `(u*, w*)` of the collar such that
  every packing of the collar has `u ≥ u*`, with equality only at `w = w*` (up to the gauge
  already built into `InNbhd`). Equivalently, every other packing of the collar has `u > u*`.

The definitions below are those of `N19Opt` (same names, namespaces, and bodies).
Some numerals are written with explicit `@OfNat` / `@Fin.instOfNat` terms so that
Comparator sees the same auto-generated `_proof_N` lemma names as the library,
which defines these constants in several modules. A `-- Readable body:` comment
above each such definition records the original, human-readable form.
-/

@[expose] public section

namespace SphereTriangles

/-- A point in Euclidean 3-space ℝ³. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Standard Euclidean dot product on ℝ³. -/
def dot (u v : Vec3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard 3D cross product u × v. -/
def cross (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

/-- Scalar triple product det(u, v, w) = ⟨u × v, w⟩. -/
def det3 (u v w : Vec3) : ℝ :=
  dot (cross u v) w

/-- The unit 2-sphere S² ⊂ ℝ³. -/
def UnitSphere : Set Vec3 :=
  {x : Vec3 | dot x x = 1}

/-- A spherical triangle on S² represented by an ordered triple of positively oriented
    unit vertices (v₀, v₁, v₂) lying in an open hemisphere (det(v₀, v₁, v₂) > 0). -/
structure SphericalTriangle where
  v : Fin 3 → Vec3
  unit_vertices : ∀ k : Fin 3, dot (v k) (v k) = 1
  pos_oriented : det3 (v 0) (v 1) (v 2) > 0

namespace SphericalTriangle

/-- The three unnormalized inward-pointing edge normals n_k = v_{k+1} × v_{k+2}. -/
def edgeNormal (T : SphericalTriangle) (k : Fin 3) : Vec3 :=
  Fin.cases (cross (T.v 1) (T.v 2))
    (Fin.cases (cross (T.v 2) (T.v 0)) (fun _ => cross (T.v 0) (T.v 1))) k

/-- The open interior int(T) ⊂ S² is the intersection of S² with the three open
    linear half-spaces ⟨n_k, x⟩ > 0. -/
def openInterior (T : SphericalTriangle) : Set Vec3 :=
  {x ∈ UnitSphere | ∀ k : Fin 3, dot (T.edgeNormal k) x > 0}

/-- A spherical triangle is equilateral with edge cosine `cos_a = cos(a)` if every pair
    of distinct vertices has inner product `cos_a`. By the spherical law of cosines,
    an interior vertex angle `θ ∈ (π/3, 2π/3)` corresponds to `cos_a = cos θ / (1 - cos θ)`. -/
def IsEquilateralWithEdgeCos (T : SphericalTriangle) (cos_a : ℝ) : Prop :=
  dot (T.v 0) (T.v 1) = cos_a ∧
  dot (T.v 1) (T.v 2) = cos_a ∧
  dot (T.v 2) (T.v 0) = cos_a

end SphericalTriangle

/-- Two spherical triangles have disjoint open interiors on S². -/
def DisjointInteriors (T₁ T₂ : SphericalTriangle) : Prop :=
  Disjoint T₁.openInterior T₂.openInterior

namespace N19Opt

open Real
open scoped BigOperators

noncomputable section

set_option linter.auxLemma false

/-- Auxiliary `NeZero` / `AtLeastTwo` lemmas, named to match those auto-generated
  in `N19Opt.Statement` (a separate module, so they are not reused from `dot`).
  Comparator requires the constants in the elaborated terms to be identical. -/
theorem qapply._proof_1 :
    @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (2 + 1) :=
  @Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
theorem qapply._proof_2 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat (1 : Nat) (@Nat.instNeZeroSucc (0 : Nat))

/-- The unnormalized rotation of the quaternion `(a, b, c, d)`; it is `(a²+b²+c²+d²)` times a rotation. -/
-- Readable body: `![(a*a+b*b-c*c-d*d) * x 0 + 2*(b*c-a*d) * x 1 + 2*(b*d+a*c) * x 2, 2*(b*c+a*d) * x 0 + (a*a-b*b+c*c-d*d) * x 1 + 2*(c*d-a*b) * x 2, 2*(b*d-a*c) * x 0 + 2*(c*d+a*b) * x 1 + (a*a-b*b-c*c+d*d) * x 2]`
def qapply (a b c d : ℝ) (x : Vec3) : Vec3 :=
  ![(a*a+b*b-c*c-d*d) * x (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 0))) + (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast qapply._proof_2))*(b*c-a*d) * x (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 1))) + (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast qapply._proof_2))*(b*d+a*c) * x (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 2))),
    (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast qapply._proof_2))*(b*c+a*d) * x (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 0))) + (a*a-b*b+c*c-d*d) * x (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 1))) + (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast qapply._proof_2))*(c*d-a*b) * x (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 2))),
    (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast qapply._proof_2))*(b*d-a*c) * x (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 0))) + (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast qapply._proof_2))*(c*d+a*b) * x (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 1))) + (a*a-b*b-c*c+d*d) * x (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 2)))]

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
-- Readable body: `qapply 1 (w i 0) (w i 1) (w i 2) (qapply (quat i 0) (quat i 1) (quat i 2) (quat i 3) (refv u k))`
def vert (u : ℝ) (w : Fin 19 → Vec3) (i : Fin 19) (k : Fin 3) : Vec3 :=
  qapply 1 (w i (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 0)))) (w i (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 1)))) (w i (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 2)))) (qapply (quat i 0) (quat i 1) (quat i 2) (quat i 3) (refv u k))

/-- Open spherical triangle spanned by three directions. -/
-- Readable body: `{x ∈ UnitSphere | ∀ k : Fin 3, 0 < dot (cross (P (k + 1)) (P (k + 2))) x}`
def coneInt (P : Fin 3 → Vec3) : Set Vec3 :=
  {x ∈ UnitSphere | ∀ k : Fin 3, 0 < dot (cross (P (k + (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 1))))) (P (k + (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 2)))))) x}

/-- The nineteen triangles of `(u, w)` have pairwise disjoint interiors. -/
def ConfigDisjoint (u : ℝ) (w : Fin 19 → Vec3) : Prop :=
  ∀ i j, i ≠ j → Disjoint (coneInt (vert u w i)) (coneInt (vert u w j))

/-- Squared radius of the neighborhood: `R = 1.5·10⁻⁴ - 10⁻⁴⁰`. -/
def Rsq : ℝ := (15 / 10 ^ 5 - 1 / 10 ^ 40) ^ 2

/-- The neighborhood condition (gauge `w 0 = 0` and the Euclidean ball). -/
-- Readable body: `w 0 = 0 ∧ ∑ i, ((w i 0 - what i 0) ^ 2 + (w i 1 - what i 1) ^ 2 + (w i 2 - what i 2) ^ 2) ≤ Rsq`
def InNbhd (w : Fin 19 → Vec3) : Prop :=
  w 0 = 0 ∧ ∑ i, ((w i (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 0))) - what i (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 0)))) ^ 2 + (w i (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 1))) - what i (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 1)))) ^ 2 + (w i (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 2))) - what i (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat (n := 3) qapply._proof_1 (nat_lit 2)))) ^ 2) ≤ Rsq

/-- Certified lower bound for `u`: `û - 10⁻²²` rounded down to 24 digits. -/
def uLow : ℝ := (282855496711863651359103 : ℝ) / 10 ^ 24

/-- Edge cosine of the configurations of size `u`: `c(u) = (2u + 3u²)/(1 + 2u + 3u²)`. -/
theorem edgeCosOf._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat (1 : Nat) (@Nat.instNeZeroSucc (0 : Nat))
theorem edgeCosOf._proof_2 : Nat.AtLeastTwo (2 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat (2 : Nat) (@Nat.instNeZeroSucc (1 : Nat))

-- Readable body: `(2 * u + 3 * u ^ 2) / (1 + 2 * u + 3 * u ^ 2)`
def edgeCosOf (u : ℝ) : ℝ :=
  ((@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast edgeCosOf._proof_1)) * u + (@OfNat.ofNat ℝ (nat_lit 3) (@instOfNatAtLeastTwo ℝ (nat_lit 3) Real.instNatCast edgeCosOf._proof_2)) * u ^ 2) /
    (1 + (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast edgeCosOf._proof_1)) * u + (@OfNat.ofNat ℝ (nat_lit 3) (@instOfNatAtLeastTwo ℝ (nat_lit 3) Real.instNatCast edgeCosOf._proof_2)) * u ^ 2)

/-- The sizes `u` of packings in the collar. -/
-- Readable body: `{u | -1 / 3 < u ∧ ∃ w, InNbhd w ∧ ConfigDisjoint u w}`
def collarSizes : Set ℝ := {u | -1 / (@OfNat.ofNat ℝ (nat_lit 3) (@instOfNatAtLeastTwo ℝ (nat_lit 3) Real.instNatCast edgeCosOf._proof_2)) < u ∧ ∃ w, InNbhd w ∧ ConfigDisjoint u w}

/-- Edge cosine of the explicit packing of `Feasible.lean`. -/
def cFeas : ℝ := 116786553478667440805644624741411372747268971643207001691362126000000000000000000000 / 261731092781706387695154940854749776173997647751628054318391231447083630670567637921

namespace FC

/-- Reference vertex numerators: `refv uFeas k` is proportional to its reference vertex. -/
def fA : ℤ := 976806777227866138960589662674988052329822
def fB : ℤ := 215375127496811298066000000000000000000000

def sv : Fin 19 → Fin 4 → ℤ := ![
  ![1, 0, 0, 0],
  ![999999999999999739192750642138320802261653430775709995374538988489713047457932498126642475, -31783947052824935010885460615914394571801381974551174772386990759034276294209227, 31795747557532261712936683485339826516775042527847891059874543298039404570243107, 73186853052676949906075274714585862452891166760701327700757365920617195784172775],
  ![1000000000000000003850528738766198715181552494926371487089147101847165826748437794473508450, -53908525709024694211638637788633228756678951532623152257154602981145815573003091, 21600229019675097568219612692907397748783310660398742466184596082678593199753295, 17607717221849056865899169171607241499475318745596850006225563166326085900824042],
  ![1000000000000000207928240694016122380576339950706191914422595898780711541473768718465171358, -1305400385896389853431437162947472101883251545705585192774467617196711241814487, 18100532206221612909500624692712138030356570720063478815282665487874824757446736, 17952510783602262191729844927574710046804602887504743378704439796717936909277269],
  ![500000000000000149095941752330572700752024533832293027242361878752924879986062108150313021, -25880475008457134004056498923060781413028713190158191702527026686307260870552287, 8112561015283520973053628260725439121141447600592381916778452514147316917222004, 35002855668160903044507551535539445571827171723083622207452075229874357628151117],
  ![333333333333333199918771502592850968961098708299777881036625817233893095727985530036595870, -23620640982264950349146886316464918485660460936863979806668951081646122088464706, -11389291567840511934973858647077368331350098471494292539645818737847923204266615, 11490533699610831834702383307148056948354498714393630744139048921860324676172931],
  ![499999999999999897481008114945295641451445412456538013203021735531085993065940513782478331, -27273142178074822793484113164316321661908412877773872203345371871567451425109969, -15525958637002081740117443179843545696205958216256214657352498061740001519972009, 7544384576646696394722609088260727571839003142793564505333339314659727121159489],
  ![1000000000000000203126025682273114561186369802252958637275305482269896645226167786097306682, -46024663665888415728560334041570814271128325428394066549959574385255026904735634, -36560164974784185672949360389322521835378840523694406075399087610589341432774845, 17321506713711675560774968118954155973330805314014786229781996653610740286411421],
  ![499999999999999754481773260336368574114861516359269604714145610748696084606551582639072263, -16772816027172963403721482492983795502744620371803916629018708649667478987541136, -28470953332128096342145535210650350506293512384547215371053582493868784292154347, 7334024381972015925251329335878108781135433551870709503207836259496429434363185],
  ![1000000000000000305223716366823614803479129181692581391139124064144364451963911957596436833, -29894225221292918002043267513739421204666592581443953323488045445973541839384416, 35322935585520583109465945101975515211023601380053573635936597780240178155880039, 28995530183710765368406149213629096890005348230367105325388793451130899802242128],
  ![1000000000000000026248181761583943940324068163388386345623161498160238983723905578544719046, -31784334377867810258306453826041529327881731283887442366812641262331807444949551, 31795556110050905469458908656757472807221777000256817564717862181557711953396977, 73187667322761906417738664422474253831967152971001289977879686654092878310921822],
  ![1000000000000000119786145992148039321018560080589194050756590411991507053530840258980739438, -233466330029520005176164265538396423387579210123619209054796377740696198200, -926334205598432019475515487180138656282597615900839230040855987199317496409, 377007220527282215516324756817972916328786010334219769274509411737079726035],
  ![499999999999999770556576508921605713609968128051369034072625008652076881877214717998117811, -24631764155182239330176014393089447938892145712479270034149587409841424400472460, 3550301301791843231452569508597339991300516953029442801278933606239601664772069, 37143331150485080044276722604887270361656557298850614033072422490607203347771062],
  ![1000000000000000389003315169885712875234849732081541693854656627734042119297598446627622378, -44365489899529788330914587699606340208730770026563114543821658045204314028356905, -839969692419211015713535823806373915052621667546217668431265194725609558179136, 285479920570971706498348848278398424643645075689687820892630741305095458293597],
  ![1000000000000000002128434430889384109690631106901964914229324053145275483765596015817045137, -50418094609244376081167298145806722783804980320679488221792857025252187319672243, -7602251794007003334574448581978549136501681100184976931002133998476428828522371, 93288739221334650783097179253617810764699665261622517062804541613610924569911355],
  ![999999999999999985732365898544774259534088060664794084611048320723756062813659902385600940, -70861634583229685369264494933206853371143909442794662551647468255142677807496029, -34168413606197422879948111757209683377836719849924566170644407433528800622615708, 34472282011582076564475505962484371961122762107771316186557253954795033855347455],
  ![499999999999999857486673625791477611274875383656583993069765514342331468703886641595834047, 1851498870503978624139681974529915058190180485741343818013617110186234175298858, 7254310769134888459419082352604369703973317504206839290075565455689447450512844, 13157959534148509317887377490183366693924303763994409334382278658185483787946018],
  ![111111111111111119379930360779800527852050244078261886229500371124687888467822107823819751, 2660202413963355579401925641208475509629144572182701824210645443142759238599682, 1521726734560950493190966467102132266308303600372840121356406331272320270243627, 4363830209240915456152214072468669113347193073607334605876269805724248486240486],
  ![1000000000000000832163633731811809253762175470105681235916177130965957920538814436446961904, -69414749567443817226555069259975086248560598710084304103187943550734641929860800, 9793963955463780197859521043057413533837507973809103088451175776833631999051206, 40292137910746230383732594872962876129333519384123971912648433265406867723532821]]

/-- Size parameter of the feasible packing: `refv uFeas k` is proportional to its reference vertex. -/
def uFeas : ℝ := (fB : ℝ) / (fA - fB)

/-- Auxiliary `NeZero (3+1)` for `0 : Fin 4`, named to match `N19Opt.FeasCollar`. -/
theorem wF._proof_1 :
    @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (3 + 1) :=
  @Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))

/-- Cayley coordinates of the feasible packing. -/
-- Readable body: `fun m => (sv i m.succ : ℝ) / sv i 0`
def wF (i : Fin 19) : Vec3 :=
  fun m => (sv i m.succ : ℝ) / sv i (@OfNat.ofNat (Fin 4) (nat_lit 0) (@Fin.instOfNat (n := 4) wF._proof_1 (nat_lit 0)))

end FC

namespace Sh

/-- Auxiliary `AtLeastTwo` lemmas, named to match those auto-generated in `N19Opt.Sh.Common`. -/
theorem uStar._proof_1 : Nat.AtLeastTwo (282855496711863651363864 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat (282855496711863651363864 : Nat)
    (@Nat.instNeZeroSucc (282855496711863651363863 : Nat))
theorem uStar._proof_2 : Nat.AtLeastTwo (9 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat (9 : Nat) (@Nat.instNeZeroSucc (8 : Nat))

/-- The level of the localization theorem: `⌈uFeas⌉` at 24 digits. -/
-- Readable body: `(282855496711863651363865 : ℝ) / 10 ^ 24`
noncomputable def uStar : ℝ :=
  (@OfNat.ofNat ℝ (nat_lit 282855496711863651363865) (@instOfNatAtLeastTwo ℝ (nat_lit 282855496711863651363865) Real.instNatCast uStar._proof_1)) /
    (@OfNat.ofNat ℝ (nat_lit 10) (@instOfNatAtLeastTwo ℝ (nat_lit 10) Real.instNatCast uStar._proof_2)) ^ 24

theorem rhoSq._proof_1 : Nat.AtLeastTwo (11 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat (11 : Nat) (@Nat.instNeZeroSucc (10 : Nat))
theorem rhoSq._proof_2 : Nat.AtLeastTwo (9 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat (9 : Nat) (@Nat.instNeZeroSucc (8 : Nat))

/-- Squared radius of the localization ball: `ρ = 1.2·10⁻⁹`. -/
-- Readable body: `(12 / 10 ^ 10) ^ 2`
def rhoSq : ℝ :=
  ((@OfNat.ofNat ℝ (nat_lit 12) (@instOfNatAtLeastTwo ℝ (nat_lit 12) Real.instNatCast rhoSq._proof_1)) / (@OfNat.ofNat ℝ (nat_lit 10) (@instOfNatAtLeastTwo ℝ (nat_lit 10) Real.instNatCast rhoSq._proof_2)) ^ 10) ^ 2

theorem distSq._proof_1 :
    @NeZero Nat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))) (2 + 1) :=
  @Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))

/-- Squared distance of `w` to the reference point `what`. -/
-- Readable body: `∑ i, ((w i 0 - what i 0) ^ 2 + (w i 1 - what i 1) ^ 2 + (w i 2 - what i 2) ^ 2)`
def distSq (w : Fin 19 → Vec3) : ℝ :=
  ∑ i, ((w i (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat (n := 3) distSq._proof_1 (nat_lit 0))) - what i (@OfNat.ofNat (Fin 3) (nat_lit 0) (@Fin.instOfNat (n := 3) distSq._proof_1 (nat_lit 0)))) ^ 2 + (w i (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat (n := 3) distSq._proof_1 (nat_lit 1))) - what i (@OfNat.ofNat (Fin 3) (nat_lit 1) (@Fin.instOfNat (n := 3) distSq._proof_1 (nat_lit 1)))) ^ 2 + (w i (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat (n := 3) distSq._proof_1 (nat_lit 2))) - what i (@OfNat.ofNat (Fin 3) (nat_lit 2) (@Fin.instOfNat (n := 3) distSq._proof_1 (nat_lit 2)))) ^ 2)

end Sh

open FC
open SphericalTriangle

/-- **The explicit N = 19 packing beats the icosahedron minus a face.** Nineteen congruent
  equilateral spherical triangles with pairwise disjoint interiors, edge cosine `cFeas < 1/√5`,
  and vertex angle above `72°`. -/
theorem n19opt_beats_ico :
    (∃ T : Fin 19 → SphericalTriangle,
      (∀ i, (T i).IsEquilateralWithEdgeCos cFeas) ∧ ∀ i j, i ≠ j → DisjointInteriors (T i) (T j)) ∧
    cFeas < 1 / Real.sqrt 5 ∧ 2 * π / 5 < Real.arccos (cFeas / (1 + cFeas)) := by
  sorry

/-- **Collar optimum, two-sided.**
  (1) every packing in the collar has `u ≥ uLow`;
  (2) the explicit packing `(uFeas, wF)` is a packing in the collar;
  (3) `uFeas - uLow` is the explicit rational below (about `4.76·10⁻²¹`);
  (4) its edge cosine is `cFeas`, the edge cosine of `Feasible.lean`. -/
theorem collar_optimum :
    (∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w → uLow ≤ u) ∧
    (-1 / 3 < uFeas ∧ InNbhd wF ∧ ConfigDisjoint uFeas wF) ∧
    uFeas - uLow = (1812750206887938857864494824912810172040965167 : ℝ) /
      380715824865527420447294831337494026164911000000000000000000000000 ∧
    edgeCosOf uFeas = cFeas := by
  sorry

/-- The infimum of the collar sizes lies in `[uLow, uFeas]`, an interval of length below `5·10⁻²¹`. -/
theorem collar_inf :
    uFeas ∈ collarSizes ∧ uLow ≤ sInf collarSizes ∧ sInf collarSizes ≤ uFeas ∧
      0 < uFeas - uLow ∧ uFeas - uLow < 5 / 10 ^ 21 := by
  sorry

namespace Kz

open Sh

/-- **Strict local maximum, attained and unique in the collar (up to gauge).** There is a packing
`(u*, w*)` in the collar such that every packing in the collar has `u ≥ u*`, with equality only at
`w = w*`. -/
theorem collar_strict_max : ∃ (us : ℝ) (ws : Fin 19 → Vec3), uLow ≤ us ∧ us ≤ uStar ∧ InNbhd ws ∧
    ConfigDisjoint us ws ∧ ∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w →
      us ≤ u ∧ (u = us → w = ws) := by
  sorry

/-- **Isolated strict local maximum.** The packing `(u*, w*)` lies in the collar, and every other packing
of the collar (`w ≠ w*`) has `u > u*`, i.e. a strictly smaller vertex angle. -/
theorem collar_isolated : ∃ (us : ℝ) (ws : Fin 19 → Vec3), -1 / 3 < us ∧ InNbhd ws ∧ ConfigDisjoint us ws ∧
    ∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w → w ≠ ws → us < u := by
  sorry

end Kz

namespace Sh

open FC

/-- **Collar optimum, localized.**
  (1) `uFeas ≤ uStar < uFeas + 10⁻²⁴`;
  (2) every packing of the collar has `u ≥ uLow` (`collar_optimum`), and if `u ≤ uStar` (in
      particular if it is at least as good as the feasible packing) it lies within
      distance `ρ = 1.2·10⁻⁹` of `what`;
  (3) the feasible packing `wF` itself lies within distance `ρ` of `what`;
  (4) every packing of the collar at distance `≥ ρ` from `what` has `u > uFeas`. -/
theorem collar_localized :
    (uFeas ≤ uStar ∧ uStar - uFeas < 1 / 10 ^ 24) ∧
    (∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w →
      uLow ≤ u ∧ (u ≤ uStar → distSq w < rhoSq)) ∧
    distSq wF < rhoSq ∧
    (∀ (u : ℝ) (w : Fin 19 → Vec3), -1 / 3 < u → InNbhd w → ConfigDisjoint u w →
      rhoSq ≤ distSq w → uFeas < u) := by
  sorry

end Sh

end

end N19Opt
end SphereTriangles
