import OMAStatements.S_arxiv_1911_13297
namespace OMA.S_arxiv_1911_13297.Disproof
open OMA.S_arxiv_1911_13297 Finset Equiv
open Function (comp_apply)
open Equiv.Perm (mul_apply)
open scoped BigOperators
abbrev F8:=Fin 8
abbrev F7:=Fin 7
abbrev F3:=Fin 3
abbrev P8:=Perm F8
abbrev Z2:=ZMod 2
abbrev S8:=Finset F8
def K17:SimpleGraph F8 where
 Adj u v:=(u=0∧v≠0)∨(v=0∧u≠0)
 symm:=⟨fun _ _ h => h.symm⟩
 loopless:=⟨fun _ h => by rcases h with ⟨h1,h2⟩|⟨h1,h2⟩<;>exact h2 h1⟩
lemma ef0 (e:Edge K17):first e=0:=by
 rcases e.2.2 with ⟨h,_⟩|⟨h,_⟩;exact h;exfalso;have t:=e.2.1;rw [h] at t;exact Fin.not_lt_zero _ t
lemma es0 (e:Edge K17):second e≠0:=by have t:first e<second e:=e.2.1;rw [ef0 e] at t;exact ne_of_gt t
lemma kPl:IsPlanar K17:=by
 refine ⟨fun v => if v=0 then (0,0) else ((v.val:ℝ),1),?_,?_,?_⟩
 . intro u v h;by_cases hu:u=0<;>by_cases hv:v=0
   . rw [hu,hv]
   . simp [hu,hv] at h
   . simp [hu,hv] at h
   . simp [hu,hv] at h;exact Fin.ext (Nat.cast_injective h)
 . rintro e v ⟨a,b,ha,hb,hab,hq⟩
   simp [ef0 e,es0 e] at hq;by_cases hv:v=0<;>(simp [hv] at hq;linarith)
 . intro e f hef;rw [Set.disjoint_left]
   rintro q ⟨a1,b1,ha1,hb1,hab1,hq1⟩ ⟨a2,b2,ha2,hb2,hab2,hq2⟩
   have h1:=ef0 e;have h2:=ef0 f;simp [h1,es0 e] at hq1;simp [h2,es0 f] at hq2
   have heq:=hq1.trans hq2.symm;simp only [Prod.mk.injEq] at heq
   exact hef (Subtype.ext (Prod.ext (h1.trans h2.symm) (Fin.ext (Nat.cast_injective (mul_left_cancel₀ (ne_of_gt hb1) (by rw [<-heq.2] at heq;exact heq.1))))))
def gA:F8->F8->F8
 | 0,b=>b
 | 1,b=>match b with|0=>1|1=>0|2=>3|3=>2|4=>5|5=>4|6=>7|7=>6
 | 2,b=>match b with|0=>2|1=>3|2=>0|3=>1|4=>6|5=>7|6=>4|7=>5
 | 3,b=>match b with|0=>3|1=>2|2=>1|3=>0|4=>7|5=>6|6=>5|7=>4
 | 4,b=>match b with|0=>4|1=>5|2=>6|3=>7|4=>0|5=>1|6=>2|7=>3
 | 5,b=>match b with|0=>5|1=>4|2=>7|3=>6|4=>1|5=>0|6=>3|7=>2
 | 6,b=>match b with|0=>6|1=>7|2=>4|3=>5|4=>2|5=>3|6=>0|7=>1
 | 7,b=>match b with|0=>7|1=>6|2=>5|3=>4|4=>3|5=>2|6=>1|7=>0
def gM:F8->F8->F8
 | 0,_=>0|1,b=>b
 | 2,b=>match b with|0=>0|1=>2|2=>4|3=>6|4=>3|5=>1|6=>7|7=>5
 | 3,b=>match b with|0=>0|1=>3|2=>6|3=>5|4=>7|5=>4|6=>1|7=>2
 | 4,b=>match b with|0=>0|1=>4|2=>3|3=>7|4=>6|5=>2|6=>5|7=>1
 | 5,b=>match b with|0=>0|1=>5|2=>1|3=>4|4=>2|5=>7|6=>3|7=>6
 | 6,b=>match b with|0=>0|1=>6|2=>7|3=>1|4=>5|5=>3|6=>2|7=>4
 | 7,b=>match b with|0=>0|1=>7|2=>5|3=>2|4=>1|5=>6|6=>4|7=>3
def gI:F8->F8|0=>0|1=>1|2=>5|3=>6|4=>7|5=>2|6=>3|7=>4
def fr:F8->F8|0=>0|1=>1|2=>4|3=>5|4=>6|5=>7|6=>2|7=>3
def fP:F3->F8->F8|0,x=>x|1,x=>fr x|2,x=>fr (fr x)
def a7:F7->F7->F7|⟨a,_⟩,⟨b,_⟩=>if h:a+b<7 then ⟨a+b,h⟩ else ⟨a+b-7,by omega⟩
def s7 (j i:F7):F7:=if h:i.val≤j.val then ⟨j.val-i.val,by omega⟩ else ⟨j.val+7-i.val,by omega⟩
def m7:F3->F7->F7|0,x=>x|1,x=>a7 x x|2,x=>let y:=a7 x x;a7 y y
def f21 (a:F3)(b j:F7):F8:=(a7 (m7 a j) b).succ
def iW (a b c d e:F8):Bool:=let q (u v w x y:F8):=a==u&&b==v&&c==w&&d==x&&e==y
 q 3 4 6 7 5||q 3 4 7 5 6||q 3 4 7 6 5||q 4 3 5 7 6||q 4 5 3 6 7||q 6 4 5 7 3
def iP (a b c d e f:F8):Bool:=let q (u v w x y z:F8):=a==u&&b==v&&c==w&&d==x&&e==y&&f==z;q 2 3 6 7 5 4||q 2 4 3 6 5 7||q 2 4 6 7 5 3
def iN (a b c d e f:F8):Bool:=let q (u v w x y z:F8):=a==u&&b==v&&c==w&&d==x&&e==y&&f==z;q 2 3 4 6 7 5||q 2 3 5 4 7 6||q 2 3 7 5 6 4
def iP0 (x0 x1 x2 x3 x4 x5 x6 x7:F8):Bool :=
 let t (a b c:F8):=x5==a&&x6==b&&x7==c
 match x0,x1,x2 with
 | 0,1,2=>match x3,x4 with
  | 3,4=>t 5 6 7||t 7 5 6|3,5=>t 4 7 6||t 6 7 4||t 7 4 6||t 7 6 4|3,6=>t 4 7 5||t 5 4 7||t 7 4 5||t 7 5 4|3,7=>t 5 4 6
  | 4,3=>t 6 5 7||t 7 6 5|4,5=>t 3 6 7||t 3 7 6|4,6=>t 3 5 7|4,7=>t 3 5 6||t 3 6 5|5,3=>t 7 4 6
  | 5,4=>t 3 6 7||t 3 7 6||t 7 3 6||t 7 6 3|5,6=>t 3 7 4||t 7 3 4||t 7 4 3|5,7=>t 4 6 3|6,3=>t 5 4 7||t 5 7 4|6,7=>t 4 3 5||t 5 3 4|_,_=>false
 | 0,1,3=>x3==5&&x4==2&&t 7 4 6
 | 1,2,0=>
  let ok (a b c:F8):=(x5==a&&((x6==b&&x7==c)||(x6==c&&x7==b)))||(x5==b&&((x6==a&&x7==c)||(x6==c&&x7==a)))||(x5==c&&((x6==a&&x7==b)||(x6==b&&x7==a)))
  match x3,x4 with|3,4|4,3=>ok 5 6 7|3,6|6,3=>ok 4 5 7|4,5|5,4=>ok 3 6 7|5,6|6,5=>ok 3 4 7|_,_=>false
 | _,_,_=>false
def dM:F7->F3×Int|1=>(0,1)|2=>(1,1)|4=>(2,1)|6=>(0,-1)|5=>(1,-1)|_=>(2,-1)
def wTry (a:F3)(b:F7)(A:F8->F8)(p0 p1 p2:F8):Bool :=
 let d:=gI (gA p0 p1);let g (t:F7):=gM d (gA (A (f21 a b t)) p0)
 match gM d (gA p2 p0) with
 | 2=>iW (g 2) (g 3) (g 4) (g 5) (g 6)
 | 4=>iW (fr (fr (g 2))) (fr (fr (g 3))) (fr (fr (g 4))) (fr (fr (g 5))) (fr (fr (g 6)))
 | 6=>iW (fr (g 2)) (fr (g 3)) (fr (g 4)) (fr (g 5)) (fr (g 6))
 | _=>false
def wH (i j:F7)(A:F8->F8):Bool :=
 let (a,sgn):=dM (s7 j i);let b:=if sgn==1 then i else j;let P:=wTry a b A
 let x0:=A 0;let x1:=A (f21 a b 0);let x2:=A (f21 a b 1)
 P x0 x1 x2||P x0 x2 x1||P x1 x0 x2||P x1 x2 x0||P x2 x0 x1||P x2 x1 x0
def wV (i j:F7)(A:F8->F8):Int:=if wH i j A then (dM (s7 j i)).2 else 0
def zH (pr:F8->F8->F8->F8->F8->F8->Bool)(k:F7)(A:F8->F8):Bool :=
 let o (u v:F8)(a c:F3):=let d:=gI (gA u v);let g (j:F7):=fP c (gM d (gA (A (f21 a k j)) u));pr (g 1) (g 2) (g 3) (g 4) (g 5) (g 6)
 let f (u v:F8):=o u v 0 0||o u v 0 1||o u v 0 2||o u v 1 0||o u v 1 1||o u v 1 2||o u v 2 0||o u v 2 1||o u v 2 2
 f (A 0) (A k.succ)||f (A k.succ) (A 0)
def zV (k:F7)(A:F8->F8):Int:=if zH iP k A then 1 else if zH iN k A then -1 else 0
def p1 (k:F7)(A:F8->F8)(u v:F8)(a c:F3):Bool :=
 let s:=if u==0 then gI v else gI u;let g (j:F7):=fP c (gM s (A (f21 a k j)))
 iP0 (fP c (gM s u)) (fP c (gM s v)) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6)
def pV (k:F7)(A:F8->F8):Bool :=
 let f (u v:F8):=p1 k A u v 0 0||p1 k A u v 0 1||p1 k A u v 0 2||p1 k A u v 1 0||p1 k A u v 1 1||p1 k A u v 1 2||p1 k A u v 2 0||p1 k A u v 2 1||p1 k A u v 2 2
 f (A 0) (A k.succ)||f (A k.succ) (A 0)
def mF (a0 a1 a2 a3 a4 a5 a6 a7:F8):F8->F8|0=>a0|1=>a1|2=>a2|3=>a3|4=>a4|5=>a5|6=>a6|7=>a7
def pO:List F8->List (List F8)|[]=>[[]]|x::xs=>(pO xs).flatMap fun p=>(List.range (p.length+1)).map fun i=>p.take i++[x]++p.drop i
def cB (a2:F8)(p:List F8):Bool:=match p with|[a3,a4,a5,a6,a7]=>let A:=mF 0 1 a2 a3 a4 a5 a6 a7;(-(wV 0 1 A+wV 0 2 A+wV 0 3 A+wV 0 4 A+wV 0 5 A+wV 0 6 A))==2*zV 0 A|_=>true
def cD (t0 t1 t2:F8)(p:List F8):Bool:=
 match p with
 | [a3,a4,a5,a6,a7]=>
   let tm (q0 q1 q2:F8):=let A:=mF q0 q1 q2 a3 a4 a5 a6 a7;xor (if q0<q1 then pV 0 A else false) (if q0<q2 then pV 1 A else false)
   xor (xor (xor (tm t0 t1 t2) (tm t0 t2 t1)) (xor (tm t1 t0 t2) (tm t1 t2 t0))) (xor (tm t2 t0 t1) (tm t2 t1 t0))==false
 | _=>true
def sX (l:List (List F8))(f:List F8->Bool):Bool:=l.foldl (fun acc p=>xor acc (f p)) false
def pF (a0 a1 a2:F8)(p:List F8):Bool:=match p with|[a3,a4,a5,a6,a7]=>let A:=mF a0 a1 a2 a3 a4 a5 a6 a7;pV 0 A&&(zV 0 A != 0)|_=>false
set_option maxRecDepth 2000 in set_option maxHeartbeats 800000 in theorem tb:(pO [3,4,5,6,7]).all (cB 2)=true∧(pO [2,4,5,6,7]).all (cB 3)=true:=by decide
set_option maxRecDepth 2000 in set_option maxHeartbeats 1600000 in theorem td:(pO [3,4,5,6,7]).all (cD 0 1 2)=true∧(pO [0,4,5,6,7]).all (cD 1 2 3)=true∧(pO [0,3,5,6,7]).all (cD 1 2 4)=true∧(pO [0,3,4,5,6]).all (cD 1 2 7)=true:=by decide
set_option maxRecDepth 2000 in set_option maxHeartbeats 2400000 in theorem tp:sX (pO [3,4,5,6,7]) (pF 0 1 2)=true∧sX (pO [2,4,5,6,7]) (pF 0 1 3)=true∧sX (pO [3,4,5,6,7]) (pF 1 2 0)=true∧sX (pO [0,4,5,6,7]) (pF 1 2 3)=true∧sX (pO [0,3,5,6,7]) (pF 1 2 4)=false∧sX (pO [0,3,4,6,7]) (pF 1 2 5)=false∧sX (pO [0,3,4,5,7]) (pF 1 2 6)=false∧sX (pO [0,3,4,5,6]) (pF 1 2 7)=true:=by decide
lemma gAs:∀ a:F8, gA a a=0:=by decide
lemma gMz:∀ a:F8, gM a 0=0:=by decide
lemma gMa:∀ a b c:F8, gM a (gA b c)=gA (gM a b) (gM a c):=by decide
lemma gMi:∀ a:F8, a≠0->gM (gI a) a=1:=by decide
lemma gMci:∀ d a b:F8, d≠0->gM (gI (gM d a)) (gM d b)=gM (gI a) b:=by decide
lemma gAnz:∀ a b:F8, a≠b->gA a b≠0:=by decide
lemma fa:∀ a b:F8, fr (gA a b)=gA (fr a) (fr b):=by decide
lemma fm:∀ a b:F8, fr (gM a b)=gM (fr a) (fr b):=by decide
lemma fi:∀ a:F8, fr (gI a)=gI (fr a):=by decide
lemma fPf:∀ (c:F3)(x:F8), fP c (fr x)=fP (c+1) x:=by decide
lemma fr3:∀ x:F8, fr (fr (fr x))=x:=by decide
lemma a7c:∀ a b:F7, a7 a b=a7 b a:=by decide
lemma a7z:∀ a:F7, a7 a 0=a:=by decide
def rF (a:F3)(b:F7):F8->F8|0=>0|⟨k+1,h⟩=>f21 a b ⟨k,by omega⟩
lemma rFf:∀ (a1 a2:F3)(b1 b2 j:F7), rF a1 b1 (f21 a2 b2 j)=f21 (a1+a2) (a7 (m7 a1 b2) b1) j:=by decide
lemma rFb (a:F3)(b:F7):Function.Bijective (rF a b):=⟨by revert a b;decide,fun y=>(by decide:∀ a b y,∃ x,rF a b x=y) a b y⟩
noncomputable def rP (a:F3)(b:F7):P8:=ofBijective (rF a b) (rFb a b)
def shF (b:F7):F8->F8:=rF 0 b
noncomputable def shR (b:F7):P8:=rP 0 b
def aF (d u x:F8):F8:=gM d (gA x u)
lemma aFb (d u:F8)(hd:d≠0):Function.Bijective (aF d u) :=
 ⟨fun x y h=>(by decide:∀ d u x y,d≠0->aF d u x=aF d u y->x=y) d u x y hd h,fun y=>(by decide:∀ d u y,d≠0->∃ x,aF d u x=y) d u y hd⟩
def lF (s:F7)(c:F3)(x:F8):F8:=fP c (gM s.succ x)
lemma lFb (s:F7)(c:F3):Function.Bijective (lF s c) :=
 ⟨fun x y h=>(by decide:∀ s c x y,lF s c x=lF s c y->x=y) s c x y h,fun y=>(by decide:∀ s c y,∃ x,lF s c x=y) s c y⟩
noncomputable def lP (s:F7)(c:F3):P8:=ofBijective (lF s c) (lFb s c)
lemma ar (d u a b y:F8)(hd:d≠0):gM (gI (gA (aF d u a) (aF d u b))) (gA (aF d u y) (aF d u a))=gM (gI (gA a b)) (gA y a):=by
 simp only [aF,<-gMa,show ∀ p q u:F8,gA (gA p u) (gA q u)=gA p q by decide];exact gMci d _ _ hd
lemma wVa (i j:F7)(A:F8->F8)(d u:F8)(hd:d≠0):wV i j (fun x=>aF d u (A x))=wV i j A:=by unfold wV wH wTry;dsimp only;simp only [ar d u _ _ _ hd]
lemma tPf (a:F3)(b:F7)(A:F8->F8)(p0 p1 p2:F8):wTry a b (fr∘A) (fr p0) (fr p1) (fr p2)=wTry a b A p0 p1 p2:=by
 unfold wTry;dsimp only [comp_apply];simp only [<-fa,<-fi,<-fm]
 generalize gM (gI (gA p0 p1)) (gA p2 p0)=img
 have himg:img=0∨img=1∨img=2∨img=3∨img=4∨img=5∨img=6∨img=7:=by simp only [Fin.ext_iff];omega
 rcases himg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp only [show fr 0=0 from rfl,show fr 1=1 from rfl,show fr 2=4 from rfl,show fr 3=5 from rfl,show fr 4=6 from rfl,show fr 5=7 from rfl,show fr 6=2 from rfl,show fr 7=3 from rfl,fr3]
lemma wVf (i j:F7)(A:F8->F8):wV i j (fr∘A)=wV i j A:=by unfold wV wH;dsimp only [comp_apply];simp only [tPf]
lemma zVa (k:F7)(A:F8->F8)(d u:F8)(hd:d≠0):zV k (fun x=>aF d u (A x))=zV k A:=by unfold zV zH;dsimp only;simp only [ar d u _ _ _ hd]
lemma zHf (pr:F8->F8->F8->F8->F8->F8->Bool)(k:F7)(A:F8->F8):zH pr k (fr∘A)=zH pr k A:=by
 unfold zH;dsimp only [comp_apply];simp only [<-fa,<-fi,<-fm,fPf,show (0:F3)+1=1 from rfl,show (1:F3)+1=2 from rfl,show (2:F3)+1=0 from rfl]
 have h9:∀ a0 a1 a2 b0 b1 b2 c0 c1 c2:Bool,((((((((a1||a2)||a0)||b1)||b2)||b0)||c1)||c2)||c0)=((((((((a0||a1)||a2)||b0)||b1)||b2)||c0)||c1)||c2):=by decide
 change (_||_)=(_||_);congr 1<;>exact h9 _ _ _ _ _ _ _ _ _
lemma zVf (k:F7)(A:F8->F8):zV k (fr∘A)=zV k A:=by simp only [zV,zHf]
lemma zVL (k s:F7)(c:F3)(A:F8->F8):zV k (fun x=>lF s c (A x))=zV k A:=by
 have h1:(fun x=>lF s c (A x))=(fun x=>fP c (aF s.succ 0 (A x))):=funext fun x=>by simp only [lF,aF,show ∀ a:F8,gA a 0=a by decide]
 rw [h1];have hf:∀ f:F8->F8,zV k (fun x=>fP c (f x))=zV k f:=fun f=>by fin_cases c;rfl;exact zVf k f;exact (zVf k (fr∘f)).trans (zVf k f)
 rw [hf];exact zVa k A s.succ 0 (Fin.succ_ne_zero s)
lemma zVsh (k b:F7)(A:F8->F8):zV k (fun x=>A (shF b x))=zV (a7 k b) A:=by
 have hz:∀ pr,zH pr k (fun x=>A (shF b x))=zH pr (a7 k b) A:=fun pr=>by
  unfold zH;dsimp only;simp only [show shF b 0=0 from rfl,show shF b k.succ=(a7 k b).succ by change f21 0 b k=(a7 k b).succ;simp [f21,m7,a7c,a7z],
   show ∀ (a:F3)(j:F7),shF b (f21 a k j)=f21 a (a7 k b) j from fun a j=>by simpa [shF,zero_add,m7] using rFf 0 a b k j]
 simp only [zV,hz]
lemma f21sf (k:F7)(a:F3)(j:F7)(hj:j≠0):swap (0:F8) k.succ (f21 a k j)=f21 a k j :=
 have h:=(by decide:∀ (k:F7)(a:F3)(j:F7),j≠0->f21 a k j≠0∧f21 a k j≠k.succ) k a j hj;swap_apply_of_ne_of_ne h.1 h.2
lemma zVs (k:F7)(A:F8->F8):zV k (fun x=>A (swap 0 k.succ x))=zV k A:=by
 have hz:∀ pr,zH pr k (fun x=>A (swap 0 k.succ x))=zH pr k A:=fun pr=>by
  simp only [zH,swap_apply_left,swap_apply_right,f21sf k _ 1 (by decide),f21sf k _ 2 (by decide),f21sf k _ 3 (by decide),f21sf k _ 4 (by decide),f21sf k _ 5 (by decide),f21sf k _ 6 (by decide)];exact Bool.or_comm _ _
 simp only [zV,hz]
lemma pVs (k:F7)(A:F8->F8):pV k (fun x=>A (swap 0 k.succ x))=pV k A:=by
 simp only [pV,p1,swap_apply_left,swap_apply_right,f21sf k _ 1 (by decide),f21sf k _ 2 (by decide),f21sf k _ 3 (by decide),f21sf k _ 4 (by decide),f21sf k _ 5 (by decide),f21sf k _ 6 (by decide)];exact Bool.or_comm _ _
lemma o3r (c:F3)(f:F3->Bool):((f (0+c)||f (1+c))||f (2+c))=((f 0||f 1)||f 2):=by
 have hc:c=0∨c=1∨c=2:=by simp only [Fin.ext_iff];omega
 rcases hc with rfl|rfl|rfl<;>(simp only [show (0:F3)+0=0 from rfl,show (1:F3)+0=1 from rfl,show (2:F3)+0=2 from rfl,show (0:F3)+1=1 from rfl,show (1:F3)+1=2 from rfl,show (2:F3)+1=0 from rfl,show (0:F3)+2=2 from rfl,show (1:F3)+2=0 from rfl,show (2:F3)+2=1 from rfl];try (cases f 0<;>cases f 1<;>cases f 2<;>rfl))
lemma o9a (a0 a1 a2 b0 b1 b2 c0 c1 c2:Bool):((((((((a0||a1)||a2)||b0)||b1)||b2)||c0)||c1)||c2)=((((a0||a1)||a2)||((b0||b1)||b2))||((c0||c1)||c2)):=by
 cases a0<;>cases a1<;>cases a2<;>cases b0<;>cases b1<;>cases b2<;>cases c0<;>cases c1<;>cases c2<;>rfl
lemma pVL (k s:F7)(c:F3)(A:F8->F8):pV k (fun x=>lF s c (A x))=pV k A:=by
 have h1:∀ (u v:F8)(a c':F3),p1 k (fun x=>lF s c (A x)) (lF s c u) (lF s c v) a c'=p1 k A u v a (c'+c):=fun u v a c'=>by
  unfold p1;dsimp only;simp only [show ∀ (s:F7)(c c':F3)(u v x:F8),fP c' (gM (if lF s c u==0 then gI (lF s c v) else gI (lF s c u)) (lF s c x))=fP (c'+c) (gM (if u==0 then gI v else gI u) x) by decide]
 unfold pV;dsimp only;simp only [h1];change (_||_)=(_||_);congr 1<;>rw [o9a,o9a,o3r c (p1 k A _ _ 0),o3r c (p1 k A _ _ 1),o3r c (p1 k A _ _ 2)]
lemma pVR (k:F7)(a:F3)(b:F7)(A:F8->F8):pV k (fun x=>A (rF a b x))=pV (a7 (m7 a k) b) A:=by
 have h1:∀ (u v:F8)(a' c:F3),p1 k (fun x=>A (rF a b x)) u v a' c=p1 (a7 (m7 a k) b) A u v (a'+a) c:=fun u v a' c=>by unfold p1;dsimp only;simp only [rFf,add_comm a a']
 unfold pV;dsimp only [show rF a b 0=0 from rfl,show rF a b k.succ=(a7 (m7 a k) b).succ from rfl];simp only [h1];change (_||_)=(_||_)
 congr 1<;>(rw [o9a,o9a];exact o3r a (fun a'=>(p1 _ A _ _ a' 0||p1 _ A _ _ a' 1)||p1 _ A _ _ a' 2))
def mE (k:F7):Edge K17:=⟨(0,k.succ),Fin.succ_pos k,Or.inl ⟨rfl,Fin.succ_ne_zero k⟩⟩
lemma mEi:Function.Injective mE:=fun _ _ h=>Fin.succ_injective _ (congrArg (fun e:Edge K17=>e.1.2) h)
lemma eem (e:Edge K17):e=mE ((second e).pred (es0 e)):=Subtype.ext (Prod.ext (ef0 e) (by simp [mE,second]))
lemma eim (k:F7):edgeIndex (mE k)=k.val+1:=by simp [edgeIndex,first,second,mE]
def s1 (k:F7):State K17 1:=⟨{mE k},card_singleton _⟩
def s2 (i j:F7)(h:i<j):State K17 2:=⟨{mE i,mE j},card_pair (fun he=>ne_of_lt h (mEi he))⟩
lemma s1i:Function.Injective s1:=fun _ _ h=>mEi (singleton_injective (congrArg Subtype.val h))
lemma st1 (F:State K17 1):∃! k:F7,F=s1 k:=by
 obtain ⟨e,he⟩:=card_eq_one.mp F.2;have hF:F=s1 ((second e).pred (es0 e)):=Subtype.ext (by simp only [s1,he,<-eem]);exact ⟨_,hF,fun k hk=>s1i (hk.symm.trans hF)⟩
lemma st2 (F:State K17 2):∃ i j:F7,∃ h:i<j,F=s2 i j h:=by
 obtain ⟨e1,e2,hne,he⟩:=card_eq_two.mp F.2;let k1:=(second e1).pred (es0 e1);let k2:=(second e2).pred (es0 e2)
 rcases lt_or_gt_of_ne (show k1≠k2 from fun h=>hne (by rw [eem e1,eem e2];exact congrArg mE h)) with h|h
 . exact ⟨k1,k2,h,Subtype.ext (by simp only [s2,he,k1,k2,<-eem])⟩
 . exact ⟨k2,k1,h,Subtype.ext (by simp only [s2,he,pair_comm,k1,k2,<-eem])⟩
def w:Coefficients K17 2:=fun F A=>∑ i:F7,∑ j:F7,if i<j∧F.val={mE i,mE j} then wV i j A else 0
def z:Coefficients K17 1:=fun F A=>∑ k:F7,if F.val={mE k} then zV k A else 0
lemma z_s1 (k:F7)(A:P8):z (s1 k) A=zV k A:=by simp [z,s1,mEi.eq_iff]
lemma w_s2 (i j:F7)(h:i<j)(A:P8):w (s2 i j h) A=wV i j A:=by
 have hp:∀ i' j':F7,i'<j'->(({mE i',mE j'}:Finset _)={mE i,mE j}↔i'=i∧j'=j):=fun i' j' h'=>
  ⟨fun he=>by
    have h1:mE i'∈({mE i,mE j}:Finset _):=he▸mem_insert_self _ _
    have h2:mE j'∈({mE i,mE j}:Finset _):=he▸mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton,mEi.eq_iff] at h1 h2
    rcases h1 with rfl|rfl<;>rcases h2 with rfl|rfl
    . exact absurd h' (lt_irrefl _)
    . exact ⟨rfl,rfl⟩
    . exact absurd (lt_trans h h') (lt_irrefl _)
    . exact absurd h' (lt_irrefl _),
   by rintro ⟨rfl,rfl⟩;rfl⟩
 unfold w;simp only [s2];rw [sum_eq_single i]
 . rw [sum_eq_single j];simp [h]
   . intro j' _ hj';simp [show ¬(i<j'∧({mE i,mE j}:Finset _)={mE i,mE j'}) from fun h'=>hj' ((hp i j' h'.1).mp h'.2.symm).2]
   . intro h';exact absurd (mem_univ j) h'
 . intro i' _ hi';apply sum_eq_zero;intro j' _;simp [show ¬(i'<j'∧({mE i,mE j}:Finset _)={mE i',mE j'}) from fun h'=>hi' ((hp i' j' h'.1).mp h'.2.symm).1]
 . intro h';exact absurd (mem_univ i) h'
lemma sc1 (k:F7)(u v:F8):SameComponent (s1 k).val u v↔u=v∨(u=0∧v=k.succ)∨(u=k.succ∧v=0):=by
 constructor
 . intro h;induction h with
   | rel a b hab=>rcases hab with ⟨e,he,rfl,rfl⟩;simp only [s1,mem_singleton] at he;subst he;exact Or.inr (Or.inl ⟨rfl,rfl⟩)
   | refl _=>exact Or.inl rfl
   | symm _ _ _ ih=>rcases ih with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>tauto
   | trans _ _ _ _ _ ih1 ih2=>rcases ih1 with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>rcases ih2 with rfl|⟨h1,h2⟩|⟨h1,h2⟩<;>simp_all
 . rintro (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
   . exact Relation.EqvGen.refl _
   . exact Relation.EqvGen.rel _ _ ⟨mE k,mem_singleton_self _,rfl,rfl⟩
   . exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨mE k,mem_singleton_self _,rfl,rfl⟩)
lemma sc2 (i j:F7)(h:i<j)(u v:F8):SameComponent (s2 i j h).val u v↔u=v∨(u∈({0,i.succ,j.succ}:S8)∧v∈({0,i.succ,j.succ}:S8)):=by
 constructor
 . intro hc;induction hc with
   | rel a b hab=>rcases hab with ⟨e,he,rfl,rfl⟩;simp only [s2,mem_insert,mem_singleton] at he;rcases he with rfl|rfl<;>right<;>simp [first,second,mE]
   | refl _=>exact Or.inl rfl
   | symm _ _ _ ih=>rcases ih with rfl|⟨h1,h2⟩;exact Or.inl rfl;exact Or.inr ⟨h2,h1⟩
   | trans _ _ _ _ _ ih1 ih2=>rcases ih1 with rfl|⟨h1,_⟩;exact ih2;rcases ih2 with rfl|⟨_,h2⟩;exact Or.inr ⟨h1,‹_›⟩;exact Or.inr ⟨h1,h2⟩
 . rintro (rfl|⟨hu,hv⟩);exact Relation.EqvGen.refl _
   have h0:∀ x∈({0,i.succ,j.succ}:S8),SameComponent (s2 i j h).val 0 x:=fun x hx=>by
    simp only [mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl|rfl
    . exact Relation.EqvGen.refl _
    . exact Relation.EqvGen.rel _ _ ⟨mE i,mem_insert_self _ _,rfl,rfl⟩
    . exact Relation.EqvGen.rel _ _ ⟨mE j,mem_insert_of_mem (mem_singleton_self _),rfl,rfl⟩
   exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h0 u hu)) (h0 v hv)
lemma zic:IsChain z:=by
 intro F A B hB;obtain ⟨k,rfl,_⟩:=st1 F;rw [z_s1,z_s1]
 have hf:∀ x:F8,x≠0->x≠k.succ->B x=x:=fun x h0 hk=>by have:=(sc1 k x (B x)).mp (hB x);tauto
 rcases (sc1 k 0 (B 0)).mp (hB 0) with h00|⟨_,h0k⟩|⟨h0k,_⟩
 . have hkk:B k.succ=k.succ:=by
    rcases (sc1 k k.succ (B k.succ)).mp (hB k.succ) with h|⟨h,_⟩|⟨_,h⟩
    . exact h.symm
    . exact absurd h (Fin.succ_ne_zero k)
    . exact absurd (h00.symm.trans h.symm) (fun he=>Fin.succ_ne_zero k (B.injective he).symm)
   rw [show B=1 from Equiv.ext fun x=>by by_cases hx0:x=0;rw [hx0,<-h00];rfl;by_cases hxk:x=k.succ;rw [hxk,hkk];rfl;exact hf x hx0 hxk,mul_one]
 . have hk0:B k.succ=0:=by
    rcases (sc1 k k.succ (B k.succ)).mp (hB k.succ) with h|⟨h,_⟩|⟨_,h⟩
    . exact absurd (h0k.trans h) (fun he=>Fin.succ_ne_zero k (B.injective he).symm)
    . exact absurd h (Fin.succ_ne_zero k)
    . exact h
   rw [show B=swap 0 k.succ from Equiv.ext fun x=>by by_cases hx0:x=0;rw [hx0,h0k,swap_apply_left];by_cases hxk:x=k.succ;rw [hxk,hk0,swap_apply_right];rw [hf x hx0 hxk,swap_apply_of_ne_of_ne hx0 hxk]];exact zVs k A
 . exact absurd h0k (Fin.succ_ne_zero k).symm
lemma wic:IsChain w:=by
 intro F A B hB;obtain ⟨i,j,hij,rfl⟩:=st2 F;rw [w_s2,w_s2]
 obtain ⟨hset,hout⟩:=(by decide:∀ (i j:F7),i<j->let p:=dM (s7 j i);let b:=if p.2==1 then i else j
  ({0,f21 p.1 b 0,f21 p.1 b 1}:S8)={0,i.succ,j.succ}∧∀ t:F7,t≠0->t≠1->f21 p.1 b t∉({0,i.succ,j.succ}:S8)) i j hij
 change wV i j (fun x=>A (B x))=wV i j A;unfold wV wH
 rcases hp:dM (s7 j i) with ⟨a,sgn⟩;simp only [hp] at hset hout ⊢;set b:=if sgn==1 then i else j
 have hf:∀ t:F7,t≠0->t≠1->B (f21 a b t)=f21 a b t:=fun t h0 h1=>by
  rcases (sc2 i j hij _ _).mp (hB (f21 a b t)) with he|⟨hm,_⟩;exact he.symm;exact absurd hm (hout t h0 h1)
 have hm:∀ x∈({0,f21 a b 0,f21 a b 1}:S8),B x∈({0,f21 a b 0,f21 a b 1}:S8):=fun x hx=>by
  rw [hset] at hx ⊢;rcases (sc2 i j hij x (B x)).mp (hB x) with he|⟨_,h2⟩;exact he▸hx;exact h2
 have h0m:=hm 0 (by simp);have h1m:=hm (f21 a b 0) (by simp);have h2m:=hm (f21 a b 1) (by simp)
 simp only [mem_insert,mem_singleton] at h0m h1m h2m
 have htw:∀ p0 p1 p2:F8,wTry a b (fun x=>A (B x)) (A p0) (A p1) (A p2)=wTry a b A (A p0) (A p1) (A p2):=fun p0 p1 p2=>by
  unfold wTry;simp only [hf 2 (by decide) (by decide),hf 3 (by decide) (by decide),hf 4 (by decide) (by decide),hf 5 (by decide) (by decide),hf 6 (by decide) (by decide)]
 simp only [htw]
 have hsym:∀ (P:F8->F8->F8->Bool)(x0 x1 x2 y0 y1 y2:F8),(y0=x0∨y0=x1∨y0=x2)->(y1=x0∨y1=x1∨y1=x2)->(y2=x0∨y2=x1∨y2=x2)->
  y0≠y1->y0≠y2->y1≠y2->(P y0 y1 y2||P y0 y2 y1||P y1 y0 y2||P y1 y2 y0||P y2 y0 y1||P y2 y1 y0)=(P x0 x1 x2||P x0 x2 x1||P x1 x0 x2||P x1 x2 x0||P x2 x0 x1||P x2 x1 x0):=by
  intro P x0 x1 x2 y0 y1 y2 hy0 hy1 hy2 h01 h02 h12
  rcases hy0 with h0|h0|h0<;>rcases hy1 with h1|h1|h1<;>rcases hy2 with h2|h2|h2
  all_goals (try rw [h0] at h01 h02 ⊢);(try rw [h1] at h01 h12 ⊢);(try rw [h2] at h02 h12 ⊢)
  all_goals first|exact absurd rfl h01|exact absurd rfl h02|exact absurd rfl h12|
   (cases P x0 x1 x2<;>cases P x0 x2 x1<;>cases P x1 x0 x2<;>cases P x1 x2 x0<;>cases P x2 x0 x1<;>cases P x2 x1 x0<;>rfl)
 rw [hsym (fun p0 p1 p2=>wTry a b A (A p0) (A p1) (A p2)) 0 (f21 a b 0) (f21 a b 1) (B 0) (B (f21 a b 0)) (B (f21 a b 1)) h0m h1m h2m
  (fun h=>(Fin.succ_ne_zero _).symm (B.injective h)) (fun h=>(Fin.succ_ne_zero _).symm (B.injective h)) (fun h=>(by decide:∀ (a:F3)(b:F7),f21 a b 0≠f21 a b 1) a b (B.injective h))]
def bT (c:Coefficients K17 2)(A:P8)(k j:F7):ℤ :=
 if h:j=k then 0 else if hlt:j<k then c (s2 j k hlt) A else -c (s2 k j (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h))) A
lemma bs1 (c:Coefficients K17 2)(k:F7)(A:P8):boundary c (s1 k) A=∑ j:F7,bT c A k j:=by
 classical
 unfold boundary
 refine (Fintype.sum_equiv (ofBijective mE ⟨mEi,fun e=>⟨_,(eem e).symm⟩⟩) _ _ fun j=>?_).symm
 symm;change (if h:mE j∈(s1 k).val then (0:ℤ) else (-1:ℤ)^((s1 k).val.filter (fun f=>edgeIndex f<edgeIndex (mE j))).card*c ⟨insert (mE j) (s1 k).val,_⟩ A)=_
 simp only [bT,s1,mem_singleton,mEi.eq_iff];by_cases hjk:j=k;simp [hjk]
 simp only [hjk,↓reduceDIte,↓reduceIte]
 have hflt:(filter (fun f:Edge K17=>edgeIndex f<edgeIndex (mE j)) {mE k}).card=if k<j then 1 else 0:=by simp only [filter_singleton,eim,Fin.lt_def];split_ifs<;>simp_all<;>omega
 by_cases hlt:j<k
 . have hnk:¬(k<j):=not_lt.mpr (le_of_lt hlt)
   simp only [mem_singleton,mEi.eq_iff,hjk,hlt,hnk,↓reduceDIte,↓reduceIte,hflt,pow_zero,one_mul]
   rw [show ∀ h',(⟨insert (mE j) {mE k},h'⟩:State K17 2)=s2 j k hlt from fun _=>rfl]
 . have hkj:k<j:=lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hjk);simp only [mem_singleton,mEi.eq_iff,hjk,hlt,hkj,↓reduceDIte,↓reduceIte,hflt,pow_one,neg_one_mul]
   rw [show ∀ h',(⟨insert (mE j) {mE k},h'⟩:State K17 2)=s2 k j hkj from fun _=>Subtype.ext (pair_comm _ _)]
lemma wVst (k j:F7)(hj:j≠0)(A:F8->F8):(if a7 j k<k then wV (a7 j k) k A else -wV k (a7 j k) A)=-wV 0 j (fun x=>A (shF k x)):=by
 obtain ⟨ha,hb,hs⟩:=(by decide:∀ (k j:F7),j≠0->(let p1:=if a7 j k<k then dM (s7 k (a7 j k)) else dM (s7 (a7 j k) k)
  let b1:=if a7 j k<k then (if p1.2==1 then a7 j k else k) else (if p1.2==1 then k else a7 j k)
  let s1:=if a7 j k<k then p1.2 else -p1.2;let p2:=dM (s7 j 0);let b2:=if p2.2==1 then (0:F7) else j;p1.1=p2.1∧b1=a7 b2 k∧s1=-p2.2)) k j hj
 have hsh:∀ (a:F3)(b t:F7),shF k (f21 a b t)=f21 a (a7 b k) t:=fun a b t=>by simpa [shF,zero_add,m7] using rFf 0 a k b t
 by_cases hlt:a7 j k<k
 . simp only [hlt,↓reduceIte] at ha hb hs ⊢
   have hh:wH (a7 j k) k A=wH 0 j (fun x=>A (shF k x)):=by unfold wH wTry;dsimp only;rw [ha,hb];simp only [hsh,show shF k 0=0 from rfl]
   unfold wV;rw [hh,hs];split_ifs<;>rfl
 . simp only [hlt,↓reduceIte] at ha hb hs ⊢
   have hh:wH k (a7 j k) A=wH 0 j (fun x=>A (shF k x)):=by unfold wH wTry;dsimp only;rw [ha,hb];simp only [hsh,show shF k 0=0 from rfl]
   unfold wV;rw [hh,neg_eq_iff_eq_neg.mp hs.symm];split_ifs<;>simp
lemma mpO {l p:List F8}(hp:p.Perm l):p∈pO l:=by
 induction l generalizing p with
 | nil=>have hnil:=hp.symm.nil_eq;subst hnil;exact List.mem_singleton.mpr rfl
 | cons x xs ih=>
  obtain ⟨p1,p2,he⟩:=List.append_of_mem (hp.mem_iff.mpr List.mem_cons_self);rw [he] at hp ⊢
  simp only [pO,List.mem_flatMap,List.mem_map,List.mem_range]
  exact ⟨p1++p2,ih ((List.perm_cons x).mp (List.perm_middle.symm.trans hp)),p1.length,by simp [List.length_append],by rw [List.take_left,List.drop_left];simp⟩
lemma pfn (A:P8)(a0 a1 a2:F8)(h0:A 0=a0)(h1:A 1=a1)(h2:A 2=a2) :
  [A 3,A 4,A 5,A 6,A 7].Perm (([0,1,2,3,4,5,6,7]:List F8).filter fun x=>x≠a0∧x≠a1∧x≠a2):=by
 have hall:[A 0,A 1,A 2,A 3,A 4,A 5,A 6,A 7].Perm [0,1,2,3,4,5,6,7]:=by
  rw [List.perm_ext_iff_of_nodup]
  . intro x;constructor;intro _;fin_cases x<;>simp
    intro _;have hx:=A.apply_symm_apply x;have hm:A.symm x∈([0,1,2,3,4,5,6,7]:List F8):=by generalize A.symm x=y;fin_cases y<;>simp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm ⊢;rcases hm with e|e|e|e|e|e|e|e<;>rw [<-hx,e]<;>tauto
  . refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_singleton _⟩⟩⟩⟩⟩⟩⟩<;>simp [A.injective.eq_iff]
  . decide
 have hne:∀ i:F8,i≠0->i≠1->i≠2->A i≠a0∧A i≠a1∧A i≠a2:=fun i h0' h1' h2'=>⟨by rw [<-h0];exact A.injective.ne h0',by rw [<-h1];exact A.injective.ne h1',by rw [<-h2];exact A.injective.ne h2'⟩
 simpa [h0,h1,h2,hne 3 (by decide) (by decide) (by decide),hne 4 (by decide) (by decide) (by decide),hne 5 (by decide) (by decide) (by decide),hne 6 (by decide) (by decide) (by decide),hne 7 (by decide) (by decide) (by decide)] using hall.filter (fun x:F8=>x≠a0∧x≠a1∧x≠a2)
lemma wb:boundary w=(2:ℕ)•z:=by
 funext F A;obtain ⟨k,rfl,_⟩:=st1 F;rw [bs1,Pi.smul_apply,Pi.smul_apply,z_s1,nsmul_eq_mul,Nat.cast_ofNat]
 have hsh:(∑ j:F7,bT w A k j)=-(wV 0 1 (fun x=>A (shF k x))+wV 0 2 (fun x=>A (shF k x))+wV 0 3 (fun x=>A (shF k x))+wV 0 4 (fun x=>A (shF k x))+wV 0 5 (fun x=>A (shF k x))+wV 0 6 (fun x=>A (shF k x))):=by
  have hb:Function.Bijective (fun j:F7=>a7 j k):=⟨fun x y h=>(by decide:∀ k x y,a7 x k=a7 y k->x=y) k x y h,fun y=>(by decide:∀ k y,∃ x,a7 x k=y) k y⟩
  rw [<-Equiv.sum_comp (ofBijective _ hb),show ∀ f:F7->ℤ,(∑ j:F7,f j)=f 0+f 1+f 2+f 3+f 4+f 5+f 6 from fun f=>by simp [Fin.sum_univ_succ];ring]
  have hw:∀ j:F7,j≠0->bT w A k (a7 j k)=-wV 0 j (fun x=>A (shF k x)):=fun j hj=>by
   simp only [bT,(by decide:∀ k j,j≠0->a7 j k≠k) k j hj,↓reduceDIte];split_ifs with hlt<;>(rw [w_s2];simpa [hlt] using wVst k j hj A)
  simp only [ofBijective_apply,show bT w A k (a7 0 k)=0 by simp [bT,a7c,a7z],zero_add,hw 1 (by decide),hw 2 (by decide),hw 3 (by decide),hw 4 (by decide),hw 5 (by decide),hw 6 (by decide)];ring
 rw [hsh,show zV k A=zV 0 (fun x=>A (shF k x)) by rw [zVsh,a7c,a7z]]
 set A1:P8:=A*shR k;change -(wV 0 1 A1+wV 0 2 A1+wV 0 3 A1+wV 0 4 A1+wV 0 5 A1+wV 0 6 A1)=2*zV 0 A1
 have hd:gI (gA (A1 1) (A1 0))≠0:=(by decide:∀ a b:F8,a≠b->gI (gA a b)≠0) _ _ (A1.injective.ne (by decide:(1:F8)≠0))
 set d:=gI (gA (A1 1) (A1 0));set u:=A1 0;set A2:P8:=ofBijective (aF d u) (aFb d u hd)*A1
 have h20:A2 0=0:=by simp [A2,aF,u,gAs,gMz]
 have h21:A2 1=1:=by simp [A2,aF,d,u,gMi _ (gAnz _ _ (A1.injective.ne (by decide:(1:F8)≠0)))]
 have e2:∀ j:F7,wV 0 j A1=wV 0 j A2:=fun j=>(wVa 0 j A1 d u hd).symm
 rw [e2 1,e2 2,e2 3,e2 4,e2 5,e2 6,<-zVa 0 A1 d u hd]
 obtain ⟨c,hc⟩:=(by decide:∀ x:F8,x≠0->x≠1->∃ c:F3,fP c x=2∨fP c x=3) (A2 2) (by rw [<-h20];exact A2.injective.ne (by decide:(2:F8)≠0)) (by rw [<-h21];exact A2.injective.ne (by decide:(2:F8)≠1))
 have hfb:Function.Bijective (fP c):=by fin_cases c;exact Function.bijective_id;exact ⟨by decide,fun y=>(by decide:∀ y:F8,∃ x,fr x=y) y⟩;exact ⟨by decide,fun y=>(by decide:∀ y:F8,∃ x,fr (fr x)=y) y⟩
 set A3:P8:=ofBijective (fP c) hfb*A2
 have e3:∀ j:F7,wV 0 j A2=wV 0 j A3:=fun j=>by fin_cases c;rfl;exact (wVf 0 j A2).symm;exact ((wVf 0 j (fr∘A2)).trans (wVf 0 j A2)).symm
 have ez:zV 0 A2=zV 0 A3:=by fin_cases c;rfl;exact (zVf 0 A2).symm;exact ((zVf 0 (fr∘A2)).trans (zVf 0 A2)).symm
 change -(wV 0 1 A2+wV 0 2 A2+wV 0 3 A2+wV 0 4 A2+wV 0 5 A2+wV 0 6 A2)=2*zV 0 A2;rw [e3 1,e3 2,e3 3,e3 4,e3 5,e3 6,ez]
 have h30:A3 0=0:=by simp [A3,h20];fin_cases c<;>rfl
 have h31:A3 1=1:=by simp [A3,h21];fin_cases c<;>rfl
 have hmk:(A3:F8->F8)=mF (A3 0) (A3 1) (A3 2) (A3 3) (A3 4) (A3 5) (A3 6) (A3 7):=by funext x;fin_cases x<;>rfl
 rcases hc with h|h
 . have hok:=List.all_eq_true.mp tb.1 _ (mpO (pfn A3 0 1 2 h30 h31 h));dsimp only [cB] at hok;rw [beq_iff_eq] at hok;rw [hmk,h30,h31,show A3 2=2 from h];exact hok
 . have hok:=List.all_eq_true.mp tb.2 _ (mpO (pfn A3 0 1 3 h30 h31 h));dsimp only [cB] at hok;rw [beq_iff_eq] at hok;rw [hmk,h30,h31,show A3 2=3 from h];exact hok
lemma bbK (c:Coefficients K17 2):boundary (boundary c)=0:=by
 classical
 funext F A;have hF:F.val=∅:=card_eq_zero.mp F.2
 have hsum:boundary (boundary c) F A=∑ k:F7,∑ j:F7,bT c A k j:=by
  refine (Fintype.sum_equiv (ofBijective mE ⟨mEi,fun e=>⟨_,(eem e).symm⟩⟩) _ _ fun k=>?_).symm
  symm;change (if h:mE k∈F.val then (0:ℤ) else (-1:ℤ)^(F.val.filter (fun f=>edgeIndex f<edgeIndex (mE k))).card*boundary c ⟨insert (mE k) F.val,_⟩ A)=_
  simp only [hF,notMem_empty,↓reduceDIte,filter_empty,card_empty,pow_zero,one_mul]
  rw [show ∀ h',(⟨insert (mE k) ∅,h'⟩:State K17 1)=s1 k from fun _=>Subtype.ext (by simp [s1]),bs1]
 change boundary (boundary c) F A=0;rw [hsum]
 have h2:(∑ k:F7,∑ j:F7,bT c A k j)+(∑ k:F7,∑ j:F7,bT c A k j)=0:=by
  conv_lhs=>arg 2;rw [sum_comm]
  simp only [<-sum_add_distrib];apply sum_eq_zero;intro k _;apply sum_eq_zero;intro j _
  by_cases hjk:j=k;subst hjk;simp [bT]
  rcases lt_or_gt_of_ne hjk with h|h<;>simp [bT,hjk,Ne.symm hjk,h,not_lt.mpr (le_of_lt h)]
 linarith
lemma zb:boundary z=0:=by
 have hl:∀ (c:Coefficients K17 1)(F:State K17 0)(A:P8),boundary ((2:ℕ)•c) F A=2*boundary c F A:=fun c F A=>by
  classical
  simp only [boundary,Pi.smul_apply,nsmul_eq_mul,Nat.cast_ofNat,mul_sum];apply sum_congr rfl;intro e _;split_ifs<;>ring
 funext F A;have h0:boundary (boundary w) F A=0:=congrFun (congrFun (bbK w) F) A;rw [wb,hl] at h0;change boundary z F A=0;linarith
def bz (b:Bool):Z2:=if b then 1 else 0
lemma bzx (a b:Bool):bz (xor a b)=bz a+bz b:=by cases a<;>cases b<;>decide
lemma bza (a b:Bool):bz (a&&b)=bz a*bz b:=by cases a<;>cases b<;>decide
def pair (c:Coefficients K17 1):Z2:=∑ k:F7,∑ A:P8,if A 0<A k.succ then bz (pV k A)*(c (s1 k) A:Z2) else 0
def s3 (i j:F7)(_:i<j):Fin 6->P8|0=>1|1=>swap i.succ j.succ|2=>swap 0 i.succ|3=>swap 0 i.succ*swap i.succ j.succ|4=>swap 0 j.succ*swap i.succ j.succ|5=>swap 0 j.succ
abbrev s01:Fin 6->P8:=s3 0 1 (by decide)
lemma s3sc (i j:F7)(hij:i<j)(t:Fin 6)(v:F8):SameComponent (s2 i j hij).val v (s3 i j hij t v):=by
 rw [sc2];by_cases hv:v∈({0,i.succ,j.succ}:S8)
 . right;refine ⟨hv,?_⟩
   have hsw:∀ a∈({0,i.succ,j.succ}:S8),∀ b∈({0,i.succ,j.succ}:S8),∀ x∈({0,i.succ,j.succ}:S8),swap a b x∈({0,i.succ,j.succ}:S8):=by
    intro a ha b hb x hx;by_cases h1:x=a;rw [h1,swap_apply_left];exact hb;by_cases h2:x=b;rw [h2,swap_apply_right];exact ha;rw [swap_apply_of_ne_of_ne h1 h2];exact hx
   fin_cases t<;>simp only [s3,Perm.coe_one,id_eq,Perm.coe_mul,comp_apply] <;>
    first|exact hv|exact hsw _ (by simp) _ (by simp) _ hv|exact hsw _ (by simp) _ (by simp) _ (hsw _ (by simp) _ (by simp) _ hv)
 . left;have hf:∀ a∈({0,i.succ,j.succ}:S8),∀ b∈({0,i.succ,j.succ}:S8),swap a b v=v:=fun a ha b hb=>swap_apply_of_ne_of_ne (fun h=>hv (h▸ha)) (fun h=>hv (h▸hb))
   fin_cases t<;>simp only [s3,Perm.coe_one,id_eq,Perm.coe_mul,comp_apply,hf 0 (by simp) i.succ (by simp),hf 0 (by simp) j.succ (by simp),hf i.succ (by simp) j.succ (by simp)]
lemma dz (i j:F7)(hij:i<j)(A:P8) :
  (∑ t:Fin 6,((if (A*s3 i j hij t) 0<(A*s3 i j hij t) i.succ then bz (pV i ⇑(A*s3 i j hij t)) else 0)+(if (A*s3 i j hij t) 0<(A*s3 i j hij t) j.succ then bz (pV j ⇑(A*s3 i j hij t)) else 0)))=0:=by
 obtain ⟨a,b,hab⟩:=(by decide:∀ i j:F7,i<j->∃ (a:F3)(b:F7),(a7 (m7 a 0) b=i∧a7 (m7 a 1) b=j)∨(a7 (m7 a 0) b=j∧a7 (m7 a 1) b=i)) i j hij
 set A1:P8:=A*rP a b
 have hconj:∀ x y:F8,rP a b*swap x y=swap (rP a b x) (rP a b y)*rP a b:=fun x y=>by ext z;simp [mul_apply,swap_apply_def];split_ifs<;>simp_all
 have hred:(∑ t:Fin 6,((if (A*s3 i j hij t) 0<(A*s3 i j hij t) i.succ then bz (pV i ⇑(A*s3 i j hij t)) else 0)+(if (A*s3 i j hij t) 0<(A*s3 i j hij t) j.succ then bz (pV j ⇑(A*s3 i j hij t)) else 0)))=
   ∑ t:Fin 6,((if (A1*s01 t) 0<(A1*s01 t) 1 then bz (pV 0 ⇑(A1*s01 t)) else 0)+(if (A1*s01 t) 0<(A1*s01 t) 2 then bz (pV 1 ⇑(A1*s01 t)) else 0)):=by
  have h0:rP a b 0=0:=rfl;have hs0:(0:F7).succ=(1:F8):=rfl;have hs1:(1:F7).succ=(2:F8):=rfl
  rcases hab with ⟨h1,h2⟩|⟨h1,h2⟩
  . have hf1:rP a b 1=i.succ:=by simp [rP,rF,f21,h1]
    have hf2:rP a b 2=j.succ:=by simp [rP,rF,f21,h2]
    apply sum_congr rfl;intro t _
    have heq:A1*s01 t=(A*s3 i j hij t)*rP a b:=by fin_cases t<;>simp only [A1,s01,s3,hs0,hs1,mul_one,mul_assoc,hconj,h0,hf1,hf2]<;>(rw [<-mul_assoc (rP a b),hconj,h0,mul_assoc,hconj];simp only [hf1,hf2])
    rw [heq];simp only [mul_apply,h0,hf1,hf2,show pV 0 ⇑((A*s3 i j hij t)*rP a b)=pV i ⇑(A*s3 i j hij t) by change pV 0 (fun x=>(A*s3 i j hij t) (rF a b x))=_;rw [pVR,h1],show pV 1 ⇑((A*s3 i j hij t)*rP a b)=pV j ⇑(A*s3 i j hij t) by change pV 1 (fun x=>(A*s3 i j hij t) (rF a b x))=_;rw [pVR,h2]]
  . have hf1:rP a b 1=j.succ:=by simp [rP,rF,f21,h1]
    have hf2:rP a b 2=i.succ:=by simp [rP,rF,f21,h2]
    let e6:Fin 6≃Fin 6:=ofBijective (fun t:Fin 6=>match t with|0=>0|1=>1|2=>5|3=>4|4=>3|5=>2) ⟨by decide,fun y=>by fin_cases y<;>first|exact ⟨0,rfl⟩|exact ⟨1,rfl⟩|exact ⟨2,rfl⟩|exact ⟨3,rfl⟩|exact ⟨4,rfl⟩|exact ⟨5,rfl⟩⟩
    rw [<-Equiv.sum_comp e6];apply sum_congr rfl;intro t _
    have hsc:swap j.succ i.succ=swap i.succ j.succ:=swap_comm _ _
    have heq:A1*s01 t=(A*s3 i j hij (e6 t))*rP a b:=by
     have ht:t=0∨t=1∨t=2∨t=3∨t=4∨t=5:=by omega
     have he0:e6 0=0:=rfl;have he1:e6 1=1:=rfl;have he2:e6 2=5:=rfl;have he3:e6 3=4:=rfl;have he4:e6 4=3:=rfl;have he5:e6 5=2:=rfl
     rcases ht with rfl|rfl|rfl|rfl|rfl|rfl<;>simp only [A1,s01,s3,he0,he1,he2,he3,he4,he5,hs0,hs1,mul_one,mul_assoc,hconj,h0,hf1,hf2,hsc]<;>(rw [<-mul_assoc (rP a b),hconj,h0,mul_assoc,hconj];simp only [hf1,hf2,hsc])
    rw [heq];simp only [mul_apply,h0,hf1,hf2,show pV 0 ⇑((A*s3 i j hij (e6 t))*rP a b)=pV j ⇑(A*s3 i j hij (e6 t)) by change pV 0 (fun x=>(A*s3 i j hij (e6 t)) (rF a b x))=_;rw [pVR,h1],show pV 1 ⇑((A*s3 i j hij (e6 t))*rP a b)=pV i ⇑(A*s3 i j hij (e6 t)) by change pV 1 (fun x=>(A*s3 i j hij (e6 t)) (rF a b x))=_;rw [pVR,h2]];exact add_comm _ _
 rw [hred]
 obtain ⟨s,c,hsc⟩:=(by decide:∀ x0 x1 x2:F8,x0≠x1->x0≠x2->x1≠x2->∃ (s:F7)(c:F3),({lF s c x0,lF s c x1,lF s c x2}:S8)={0,1,2}∨({lF s c x0,lF s c x1,lF s c x2}:S8)={1,2,3}∨({lF s c x0,lF s c x1,lF s c x2}:S8)={1,2,4}∨({lF s c x0,lF s c x1,lF s c x2}:S8)={1,2,7}) (A1 0) (A1 1) (A1 2) (A1.injective.ne (by decide)) (A1.injective.ne (by decide)) (A1.injective.ne (by decide))
 set A2:P8:=lP s c*A1
 have hsw:∀ (k:F7)(B:P8),(if B 0<B k.succ then bz (pV k ⇑B) else 0)+(if (B*swap (0:F8) k.succ) 0<(B*swap (0:F8) k.succ) k.succ then bz (pV k ⇑(B*swap (0:F8) k.succ)) else 0)=bz (pV k ⇑B):=fun k B=>by
  have h:pV k ⇑(B*swap (0:F8) k.succ)=pV k ⇑B:=pVs k B;simp only [mul_apply,swap_apply_left,swap_apply_right,h]
  rcases lt_or_gt_of_ne (B.injective.ne (Fin.succ_ne_zero k).symm) with h'|h'<;>simp [h',not_lt.mpr (le_of_lt h')]
 have hsw1:∀ B:P8,(∑ t:Fin 6,if (B*s01 t) 0<(B*s01 t) 1 then bz (pV 0 ⇑(B*s01 t)) else 0)=bz (pV 0 ⇑(B*s01 0))+bz (pV 0 ⇑(B*s01 1))+bz (pV 0 ⇑(B*s01 3)):=fun B=>by
  rw [Fin.sum_univ_six,show s01 2=s01 0*swap 0 1 by ext x;fin_cases x<;>decide,show s01 4=s01 1*swap 0 1 by ext x;fin_cases x<;>decide,show s01 5=s01 3*swap 0 1 by ext x;fin_cases x<;>decide,<-mul_assoc,<-mul_assoc,<-mul_assoc]
  have a0:=hsw 0 (B*s01 0);have a1:=hsw 0 (B*s01 1);have a3:=hsw 0 (B*s01 3);simp only [show (0:F7).succ=(1:F8) from rfl] at a0 a1 a3;linear_combination a0+a1+a3
 have hsw2:∀ B:P8,(∑ t:Fin 6,if (B*s01 t) 0<(B*s01 t) 2 then bz (pV 1 ⇑(B*s01 t)) else 0)=bz (pV 1 ⇑(B*s01 0))+bz (pV 1 ⇑(B*s01 1))+bz (pV 1 ⇑(B*s01 2)):=fun B=>by
  rw [Fin.sum_univ_six,show s01 5=s01 0*swap 0 2 by ext x;fin_cases x<;>decide,show s01 3=s01 1*swap 0 2 by ext x;fin_cases x<;>decide,show s01 4=s01 2*swap 0 2 by ext x;fin_cases x<;>decide,<-mul_assoc,<-mul_assoc,<-mul_assoc]
  have a0:=hsw 1 (B*s01 0);have a1:=hsw 1 (B*s01 1);have a2:=hsw 1 (B*s01 2);change (if _< _ then _ else 0)+(if _< _ then _ else 0)=_ at a0 a1 a2
  simp only [show (1:F7).succ=(2:F8) from rfl] at a0 a1 a2;linear_combination a0+a1+a2
 rw [sum_add_distrib,hsw1 A1,hsw2 A1]
 have hinvL:∀ (k:F7)(t:Fin 6),pV k ⇑(A1*s01 t)=pV k ⇑(A2*s01 t):=fun k t=>by
  have hc:(⇑(A2*s01 t):F8->F8)=fun x=>lF s c ((A1*s01 t) x):=funext fun x=>by simp [A2,lP,mul_apply]
  rw [hc,pVL]
 simp only [hinvL];rw [<-hsw1 A2,<-hsw2 A2,<-sum_add_distrib]
 have hp3:∀ t0 t1 t2:F8,({A2 0,A2 1,A2 2}:S8)={t0,t1,t2}->(pO (([0,1,2,3,4,5,6,7]:List F8).filter fun x=>x≠t0∧x≠t1∧x≠t2)).all (cD t0 t1 t2)=true->
   (∑ t:Fin 6,((if (A2*s01 t) 0<(A2*s01 t) 1 then bz (pV 0 ⇑(A2*s01 t)) else 0)+(if (A2*s01 t) 0<(A2*s01 t) 2 then bz (pV 1 ⇑(A2*s01 t)) else 0)))=0:=by
  intro t0 t1 t2 hset hall
  have h0m:t0∈({A2 0,A2 1,A2 2}:S8):=hset▸by simp
  have h1m:t1∈({A2 0,A2 1,A2 2}:S8):=hset▸by simp
  have h2m:t2∈({A2 0,A2 1,A2 2}:S8):=hset▸by simp
  have hne:t0≠t1∧t0≠t2∧t1≠t2:=by
   have hc:({t0,t1,t2}:S8).card=3:=by rw [<-hset,card_insert_of_notMem,card_pair];exact A2.injective.ne (by decide);simp [A2.injective.eq_iff]
   by_contra h;push Not at h;have:({t0,t1,t2}:S8).card≤2:=by
    by_cases h01:t0=t1;rw [show ({t0,t1,t2}:S8)={t1,t2} by ext x;simp [h01]];exact card_le_two
    by_cases h02:t0=t2;rw [show ({t0,t1,t2}:S8)={t1,t2} by ext x;simp [h02]];exact card_le_two
    rw [show ({t0,t1,t2}:S8)={t0,t2} by ext x;simp [h h01 h02]];exact card_le_two
   omega
  obtain ⟨e00,e01,e02,e10,e11,e12,e20,e21,e22,e30,e31,e32,e40,e41,e42,e50,e51,e52⟩:=(by decide:s01 0 0=0∧s01 0 1=1∧s01 0 2=2∧s01 1 0=0∧s01 1 1=2∧s01 1 2=1∧s01 2 0=1∧s01 2 1=0∧s01 2 2=2∧s01 3 0=1∧s01 3 1=2∧s01 3 2=0∧s01 4 0=2∧s01 4 1=0∧s01 4 2=1∧s01 5 0=2∧s01 5 1=1∧s01 5 2=0)
  have hex:∃ t0':Fin 6,(A2*s01 t0') 0=t0∧(A2*s01 t0') 1=t1∧(A2*s01 t0') 2=t2:=by
   simp only [mem_insert,mem_singleton] at h0m h1m h2m
   rcases h0m with h0|h0|h0<;>rcases h1m with h1|h1|h1<;>rcases h2m with h2|h2|h2
   all_goals first|(exfalso;exact hne.1 (h0.trans h1.symm))|(exfalso;exact hne.2.1 (h0.trans h2.symm))|(exfalso;exact hne.2.2 (h1.trans h2.symm))|
    (refine ⟨0,?_,?_,?_⟩<;>simp only [mul_apply,e00,e01,e02,h0,h1,h2]<;>exact rfl)|(refine ⟨1,?_,?_,?_⟩<;>simp only [mul_apply,e10,e11,e12,h0,h1,h2]<;>exact rfl)|
    (refine ⟨2,?_,?_,?_⟩<;>simp only [mul_apply,e20,e21,e22,h0,h1,h2]<;>exact rfl)|(refine ⟨3,?_,?_,?_⟩<;>simp only [mul_apply,e30,e31,e32,h0,h1,h2]<;>exact rfl)|
    (refine ⟨4,?_,?_,?_⟩<;>simp only [mul_apply,e40,e41,e42,h0,h1,h2]<;>exact rfl)|(refine ⟨5,?_,?_,?_⟩<;>simp only [mul_apply,e50,e51,e52,h0,h1,h2]<;>exact rfl)
  obtain ⟨t0',ht0,ht1,ht2⟩:=hex;set A3:P8:=A2*s01 t0'
  have hmul:∀ a b:Fin 6,∃ c:Fin 6,s01 a*s01 b=s01 c:=fun a b=>let ⟨c,hc⟩:=(by decide:∀ a b:Fin 6,∃ c:Fin 6,∀ x:F8,(s01 a*s01 b) x=s01 c x) a b;⟨c,Equiv.ext hc⟩
  choose f hf using hmul t0'
  let e:Fin 6≃Fin 6:=ofBijective f (Finite.injective_iff_bijective.mp fun x y hxy=>by
   have hxy':s01 x=s01 y:=mul_left_cancel ((hf x).trans (hxy▸(hf y).symm))
   exact (by decide:∀ x y:Fin 6,s01 x 0=s01 y 0->s01 x 1=s01 y 1->x=y) x y (Equiv.congr_fun hxy' 0) (Equiv.congr_fun hxy' 1))
  rw [<-Equiv.sum_comp e];simp only [show ∀ t:Fin 6,A2*s01 (e t)=A3*s01 t from fun t=>by simp [A3,mul_assoc,e,hf t]]
  have hok:=List.all_eq_true.mp hall _ (mpO (pfn A3 t0 t1 t2 ht0 ht1 ht2));dsimp only [cD] at hok;rw [show ∀ b:Bool,(b==false)=true↔b=false by decide] at hok
  have hmk:∀ k:Fin 6,(⇑(A3*s01 k):F8->F8)=mF (A3 (s01 k 0)) (A3 (s01 k 1)) (A3 (s01 k 2)) (A3 3) (A3 4) (A3 5) (A3 6) (A3 7):=fun k=>by
   have hf:∀ x:F8,x≥3->s01 k x=x:=(by decide:∀ (k:Fin 6)(x:F8),x≥3->s01 k x=x) k;funext x;fin_cases x<;>first|rfl|exact congrArg A3 (hf _ (by decide))
  rw [Fin.sum_univ_six];have hval:=congrArg bz hok;simp only [bzx,show bz false=0 from rfl] at hval
  simp only [show ∀ (p:Prop)[Decidable p](b:Bool),(if p then bz b else 0)=bz (if p then b else false) by intro _ _ _;split_ifs<;>rfl]
  rw [hmk 0,hmk 1,hmk 2,hmk 3,hmk 4,hmk 5];simp only [e00,e01,e02,e10,e11,e12,e20,e21,e22,e30,e31,e32,e40,e41,e42,e50,e51,e52,ht0,ht1,ht2];dsimp only [mF];simp only [add_assoc] at hval ⊢;exact hval
 rcases hsc with h|h|h|h;exact hp3 0 1 2 h td.1;exact hp3 1 2 3 h td.2.1;exact hp3 1 2 4 h td.2.2.1;exact hp3 1 2 7 h td.2.2.2
lemma pb (u:Coefficients K17 2)(hu:IsChain u):pair (boundary u)=0:=by
 unfold pair;have hneg:∀ x:ℤ,((-x:ℤ):Z2)=(x:Z2):=fun x=>by push_cast;exact CharTwo.neg_eq _
 let T (A:P8)(k j:F7):Z2:=(bT u A k j:Z2)
 have hexp:∀ k A,((boundary u (s1 k) A:ℤ):Z2)=∑ j:F7,T A k j:=fun k A=>by rw [bs1,Int.cast_sum]
 have hTs:∀ A (i j:F7)(hij:i<j),T A i j=(u (s2 i j hij) A:Z2)∧T A j i=(u (s2 i j hij) A:Z2):=fun A i j hij=>by simp [T,bT,ne_of_gt hij,ne_of_lt hij,hij,not_lt.mpr (le_of_lt hij),hneg]
 simp only [hexp,mul_sum]
 have hreord:(∑ k:F7,∑ A:P8,if A 0<A k.succ then ∑ j:F7,bz (pV k A)*T A k j else 0)=
   ∑ i:F7,∑ j:F7,if hij:i<j then ∑ A:P8,(u (s2 i j hij) A:Z2)*((if A 0<A i.succ then bz (pV i A) else 0)+(if A 0<A j.succ then bz (pV j A) else 0)) else 0:=by
  simp only [show ∀ (k:F7)(A:P8),(if A 0<A k.succ then ∑ j:F7,bz (pV k A)*T A k j else 0)=∑ j:F7,if A 0<A k.succ then bz (pV k A)*T A k j else 0 from fun k A=>by split_ifs<;>simp]
  rw [sum_comm]
  trans (∑ A:P8,∑ i:F7,∑ j:F7,if hij:i<j then (u (s2 i j hij) A:Z2)*((if A 0<A i.succ then bz (pV i A) else 0)+(if A 0<A j.succ then bz (pV j A) else 0)) else 0)
  . apply sum_congr rfl;intro A _
    have hsp:∀ (F:F7->F7->Z2),(∀ k,F k k=0)->(∑ k:F7,∑ j:F7,F k j)=∑ i:F7,∑ j:F7,if i<j then F i j+F j i else 0:=fun F hF0=>by
     have h1:(∑ k:F7,∑ j:F7,F k j)=(∑ k:F7,∑ j:F7,if k<j then F k j else 0)+(∑ k:F7,∑ j:F7,if j<k then F k j else 0):=by
      simp only [<-sum_add_distrib];apply sum_congr rfl;intro k _;apply sum_congr rfl;intro j _
      rcases lt_trichotomy k j with h|rfl|h
      . simp [h,not_lt.mpr (le_of_lt h)]
      . simp [hF0]
      . simp [h,not_lt.mpr (le_of_lt h)]
     rw [h1];conv_lhs=>arg 2;rw [sum_comm]
     simp only [<-sum_add_distrib];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;split_ifs<;>simp
    rw [hsp _ (fun k=>by simp [T,bT])];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
    by_cases hij:i<j;have ⟨h1,h2⟩:=hTs A i j hij;simp only [hij,↓reduceDIte,↓reduceIte,h1,h2];split_ifs<;>ring;simp [hij]
  . rw [sum_comm];apply sum_congr rfl;intro i _;rw [sum_comm];apply sum_congr rfl;intro j _;split_ifs<;>simp
 rw [hreord];apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _;split_ifs with hij
 . let S:Finset P8:=univ.filter fun A=>A 0<A i.succ∧A i.succ<A j.succ;let C:{A//A∈S}×Fin 6->P8:=fun p=>p.1.1*s3 i j hij p.2
   have h0i:(0:F8)≠i.succ:=(Fin.succ_ne_zero i).symm;have h0j:(0:F8)≠j.succ:=(Fin.succ_ne_zero j).symm;have hij':i.succ≠j.succ:=fun h=>ne_of_lt hij (Fin.succ_injective _ h)
   have sw1:swap i.succ j.succ 0=0:=swap_apply_of_ne_of_ne h0i h0j;have sw2:swap 0 i.succ j.succ=j.succ:=swap_apply_of_ne_of_ne h0j.symm hij'.symm;have sw3:swap 0 j.succ i.succ=i.succ:=swap_apply_of_ne_of_ne h0i.symm hij'
   have hbij:Function.Bijective C:=by
    constructor
    . rintro ⟨⟨A1,h1⟩,t1⟩ ⟨⟨A2,h2⟩,t2⟩ heq;simp only [C] at heq;have hs1:=(mem_filter.mp h1).2;have hs2:=(mem_filter.mp h2).2
      have himg:∀ (A:P8)(t:Fin 6),({(A*s3 i j hij t) 0,(A*s3 i j hij t) i.succ,(A*s3 i j hij t) j.succ}:S8)={A 0,A i.succ,A j.succ}:=fun A t=>by
       ext x;simp only [mem_insert,mem_singleton,Perm.coe_mul,comp_apply]
       fin_cases t<;>simp only [s3,Perm.coe_one,id_eq,Perm.coe_mul,comp_apply,swap_apply_left,swap_apply_right,sw1,sw2,sw3]<;>exact ⟨fun h=>by rcases h with h|h|h<;>simp [h],fun h=>by rcases h with h|h|h<;>simp [h]⟩
      have hset:({A1 0,A1 i.succ,A1 j.succ}:S8)={A2 0,A2 i.succ,A2 j.succ}:=by rw [<-himg A1 t1,heq,himg A2 t2]
      have h012:A1 0=A2 0∧A1 i.succ=A2 i.succ∧A1 j.succ=A2 j.succ:=by
       have m0:A1 0∈({A2 0,A2 i.succ,A2 j.succ}:S8):=hset▸by simp
       have m1:A1 i.succ∈({A2 0,A2 i.succ,A2 j.succ}:S8):=hset▸by simp
       have m2:A1 j.succ∈({A2 0,A2 i.succ,A2 j.succ}:S8):=hset▸by simp
       simp only [mem_insert,mem_singleton,Fin.ext_iff] at m0 m1 m2;simp only [Fin.lt_def] at hs1 hs2;simp only [Fin.ext_iff];omega
      have ht:t1=t2:=by
       have e0:=Equiv.congr_fun heq 0;have e1:=Equiv.congr_fun heq i.succ;fin_cases t1<;>fin_cases t2
       all_goals first|rfl|(exfalso;simp only [s3,Perm.coe_one,id_eq,Perm.coe_mul,comp_apply,swap_apply_left,swap_apply_right,sw1,sw2,sw3,h012.1,h012.2.1,h012.2.2,Fin.ext_iff] at e0 e1;simp only [Fin.lt_def] at hs1 hs2;omega)
      subst ht;have hA:A1=A2:=mul_right_cancel heq;subst hA;rfl
    . intro B;have hex:∃ t:Fin 6,(B*(s3 i j hij t)⁻¹) 0<(B*(s3 i j hij t)⁻¹) i.succ∧(B*(s3 i j hij t)⁻¹) i.succ<(B*(s3 i j hij t)⁻¹) j.succ:=by
       rcases lt_or_gt_of_ne (B.injective.ne h0i) with h01|h10<;>rcases lt_or_gt_of_ne (B.injective.ne hij') with h12|h21<;>rcases lt_or_gt_of_ne (B.injective.ne h0j) with h02|h20
       . exact ⟨0,by simp [s3,h01,h12]⟩
       . exact absurd (lt_trans h01 h12) (not_lt.mpr (le_of_lt h20))
       . exact ⟨1,by simp [s3,sw1,h02,h21]⟩
       . exact ⟨3,by simp [s3,mul_inv_rev,sw1,sw2,h20,h01]⟩
       . exact ⟨2,by simp [s3,sw2,h10,h02]⟩
       . exact ⟨4,by simp [s3,mul_inv_rev,sw1,sw3,h12,h20]⟩
       . exact absurd (lt_trans h21 h10) (not_lt.mpr (le_of_lt h02))
       . exact ⟨5,by simp [s3,sw3,h21,h10]⟩
      obtain ⟨t,ht⟩:=hex;exact ⟨⟨⟨B*(s3 i j hij t)⁻¹,mem_filter.mpr ⟨mem_univ _,ht⟩⟩,t⟩,by simp [C,mul_assoc]⟩
   rw [<-Equiv.sum_comp (ofBijective C hbij),Fintype.sum_prod_type];apply sum_eq_zero;intro A _
   simp only [ofBijective_apply,C,show ∀ t:Fin 6,u (s2 i j hij) (A.1*s3 i j hij t)=u (s2 i j hij) A.1 from fun t=>hu (s2 i j hij) A.1 (s3 i j hij t) (s3sc i j hij t),<-mul_sum,dz,mul_zero]
 . rfl
lemma sXs (l:List (List F8))(f:List F8->Bool):bz (sX l f)=(l.map (fun p=>bz (f p))).sum:=by
 have h:∀ (l:List (List F8))(b:Bool),bz (l.foldl (fun acc p=>xor acc (f p)) b)=bz b+(l.map (fun p=>bz (f p))).sum:=by
  intro l;induction l with|nil=>intro _;simp|cons x xs ih=>intro _;simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,bzx,add_assoc]
 have h0:=h l false;simp only [bz,Bool.false_eq_true,↓reduceIte,zero_add] at h0;exact h0
lemma pmpO {a b:List F8}(hb:b∈pO a):b.Perm a:=by
 induction a generalizing b with|nil=>simp [pO] at hb;rw [hb]|cons y ys ihy=>
  simp only [pO,List.mem_flatMap,List.mem_map] at hb;rcases hb with ⟨r,hr,k,_,rfl⟩
  have:=List.perm_middle (l₁:=r.take k) (l₂:=r.drop k) (a:=y);rw [List.take_append_drop] at this
  exact (show (r.take k++[y]++r.drop k).Perm (y::r) by simpa [List.append_assoc] using this).trans ((List.perm_cons y).mpr (ihy hr))
lemma npO {l:List F8}(hl:l.Nodup):(pO l).Nodup:=by
 induction l with|nil=>simp [pO]|cons x xs ih=>
  have ⟨hx,hxs⟩:=List.nodup_cons.mp hl;rw [pO,List.nodup_flatMap];refine ⟨fun p hp=>?_,?_⟩
  . rw [List.nodup_map_iff_inj_on List.nodup_range];intro i hi j hj heq;simp only [List.mem_range] at hi hj
    have hxp:x∉p:=fun hm=>hx ((pmpO hp).mem_iff.mp hm)
    have ha:∀ a b,a<p.length+1->b<p.length+1->a<b->p.take a++[x]++p.drop a=p.take b++[x]++p.drop b->False:=fun a b ha hb hlt hab=>by
     have hg:=congrArg (fun l=>l[a]?) hab
     have hl1:(p.take a++[x]++p.drop a)[a]?=some x:=by simp [List.append_assoc,List.length_take_of_le (by omega:a≤p.length)]
     have hl2:(p.take b++[x]++p.drop b)[a]?=p[a]?:=by rw [List.append_assoc,List.getElem?_append_left (by simp [List.length_take_of_le (by omega:b≤p.length)];omega),List.getElem?_take_of_lt hlt]
     rw [hl1,hl2] at hg;exact hxp (List.mem_of_getElem? hg.symm)
    by_contra hne;rcases lt_or_gt_of_ne hne with hlt|hlt;exact ha i j hi hj hlt heq;exact ha j i hj hi hlt heq.symm
  . exact (ih hxs).imp_of_mem fun {p q} hp hq hpq=>by
     dsimp only [Function.onFun];rw [List.disjoint_iff_ne];rintro _ hl1 _ hl2 rfl;simp only [List.mem_map,List.mem_range] at hl1 hl2
     rcases hl1 with ⟨i,_,rfl⟩;rcases hl2 with ⟨j,_,heq⟩
     have hr:∀ (r:List F8)(k:ℕ),x∉r->(r.take k++[x]++r.drop k).erase x=r:=fun r k hxr=>by
      rw [List.append_assoc,List.erase_append_right _ (fun h=>hxr (List.mem_of_mem_take h)),List.singleton_append,List.erase_cons_head,List.take_append_drop]
     have:=congrArg (fun l=>l.erase x) heq
     rw [hr p i (fun hm=>hx ((pmpO hp).mem_iff.mp hm)),hr q j (fun hm=>hx ((pmpO hq).mem_iff.mp hm))] at this;exact hpq this.symm
lemma pz:pair z=1:=by
 have hk:∀ k:F7,(∑ A:P8,if A 0<A k.succ then bz (pV k A)*(z (s1 k) A:Z2) else 0)=∑ A:P8,if A 0<A 1 then bz (pV 0 A)*(z (s1 0) A:Z2) else 0:=fun k=>by
  symm;rw [<-Equiv.sum_comp (Equiv.mulRight (shR k))];apply sum_congr rfl;intro A _
  have h1:(A*shR k) 1=A k.succ:=by simp [shR,rP,rF,f21,m7,a7c,a7z]
  have hp:pV 0 ⇑(A*shR k)=pV k ⇑A:=by change pV 0 (fun x=>A (rF 0 k x))=_;rw [pVR];simp [m7,a7c,a7z]
  have hz:zV 0 ⇑(A*shR k)=zV k ⇑A:=by change zV 0 (fun x=>A (shF k x))=_;exact (zVsh 0 k A).trans (by rw [a7c,a7z])
  simp only [Equiv.coe_mulRight,z_s1,show (A*shR k) 0=A 0 from rfl,h1,hp,hz]
 have hp7:pair z=∑ A:P8,if A 0<A 1 then bz (pV 0 A)*(zV 0 A:Z2) else 0:=by unfold pair;simp only [hk];simp only [sum_const,card_univ,Fintype.card_fin,z_s1];rw [nsmul_eq_mul,show ((7:ℕ):Z2)=1 by decide,one_mul]
 rw [hp7]
 let R960:Finset P8:=univ.filter fun A=>(A 0=0∧A 1=1∧(A 2=2∨A 2=3))∨(A 0=1∧A 1=2)
 let S01:Finset P8:=univ.filter fun A=>A 0<A 1;let n01 (B:P8):P8:=if B 0<B 1 then B else B*swap 0 1
 have hnm:∀ B:P8,n01 B∈S01:=fun B=>by simp only [S01,mem_filter,mem_univ,true_and,n01];split_ifs with h;exact h;simp only [Perm.coe_mul,comp_apply,swap_apply_left,swap_apply_right];exact lt_of_le_of_ne (not_lt.mp h) (B.injective.ne (by decide)).symm
 let D:(F7×F3)×{A//A∈R960}->{B//B∈S01}:=fun p=>⟨n01 (lP p.1.1 p.1.2*p.2.1),hnm _⟩
 have hD:Function.Bijective D:=by
  have h0f:∀ s c,lF s c 0=0:=by decide
  have hpu:∀ (s1 s2:F7)(c1 c2:F3),({lF s1 c1 1,lF s1 c1 2}:S8)={lF s2 c2 1,lF s2 c2 2}->s1=s2∧c1=c2:=by decide
  have h01u:∀ (s1 s2:F7)(c1 c2:F3)(a1 a2:F8),(a1=2∨a1=3)->(a2=2∨a2=3)->lF s1 c1 1=lF s2 c2 1->lF s1 c1 a1=lF s2 c2 a2->s1=s2∧c1=c2:=by decide
  have h0n:∀ s c x,({0,x}:S8)={lF s c 1,lF s c 2}->False:=fun s c x hs=>by
   have hm:(0:F8)∈({lF s c 1,lF s c 2}:S8):=hs▸by simp
   simp only [mem_insert,mem_singleton] at hm;exact hm.elim ((by decide:∀ s c,(0:F8)≠lF s c 1) s c) ((by decide:∀ s c,(0:F8)≠lF s c 2) s c)
  constructor
  . rintro ⟨⟨s1,c1⟩,⟨A1,h1⟩⟩ ⟨⟨s2,c2⟩,⟨A2,h2⟩⟩ heq;have hh:n01 (lP s1 c1*A1)=n01 (lP s2 c2*A2):=congrArg Subtype.val heq
    have hset:({lF s1 c1 (A1 0),lF s1 c1 (A1 1)}:S8)={lF s2 c2 (A2 0),lF s2 c2 (A2 1)}:=by
     have hns:∀ B:P8,({(n01 B) 0,(n01 B) 1}:S8)={B 0,B 1}:=fun B=>by simp only [n01];split_ifs;rfl;simp [pair_comm]
     simpa only [hns,Perm.coe_mul,comp_apply,lP,ofBijective_apply] using congrArg (fun B:P8=>({B 0,B 1}:S8)) hh
    have hr1:=(mem_filter.mp h1).2;have hr2:=(mem_filter.mp h2).2
    rcases hr1 with ⟨r10,r11,r12⟩|⟨r10,r11⟩<;>rcases hr2 with ⟨r20,r21,r22⟩|⟨r20,r21⟩
    . rw [r10,r11,r20,r21,h0f,h0f] at hset
      have he1:lF s1 c1 1=lF s2 c2 1:=by
       have hm:lF s1 c1 1∈({0,lF s2 c2 1}:S8):=hset▸by simp
       simp only [mem_insert,mem_singleton] at hm;exact hm.resolve_left ((by decide:∀ s c,lF s c 1≠0) s1 c1)
      have hlt:∀ s c (A:P8),A 0=0->A 1=1->(lP s c*A) 0<(lP s c*A) 1:=fun s c A a0 a1=>by simp only [Perm.coe_mul,comp_apply,a0,a1,lP,ofBijective_apply,h0f];exact Fin.pos_of_ne_zero ((by decide:∀ s c,lF s c 1≠0) s c)
      simp only [n01,hlt s1 c1 A1 r10 r11,hlt s2 c2 A2 r20 r21,↓reduceIte] at hh
      have he2:lF s1 c1 (A1 2)=lF s2 c2 (A2 2):=Equiv.congr_fun hh 2
      obtain ⟨rfl,rfl⟩:=h01u s1 s2 c1 c2 (A1 2) (A2 2) r12 r22 he1 he2;have hA:A1=A2:=mul_left_cancel hh;subst hA;rfl
    . rw [r10,r11,r20,r21,h0f] at hset;exact (h0n s2 c2 _ hset).elim
    . rw [r10,r11,r20,r21,h0f] at hset;exact (h0n s1 c1 _ hset.symm).elim
    . rw [r10,r11,r20,r21] at hset;obtain ⟨rfl,rfl⟩:=hpu s1 s2 c1 c2 hset
      simp only [n01,show ((lP s1 c1*A1) 0<(lP s1 c1*A1) 1)↔((lP s1 c1*A2) 0<(lP s1 c1*A2) 1) by simp [r10,r11,r20,r21]] at hh
      split_ifs at hh;have hA:A1=A2:=mul_left_cancel hh;subst hA;rfl;have hA:A1=A2:=mul_left_cancel (mul_right_cancel hh);subst hA;rfl
  . rintro ⟨B,hB⟩;have hB01:B 0<B 1:=(mem_filter.mp hB).2
    have hi:∀ s c (ρ:P8)(k a:F8),lF s c a=ρ k->((lP s c)⁻¹*ρ) k=a:=fun s c ρ k a h=>by apply (lP s c).injective;simp [lP,h]
    by_cases h0:B 0=0
    . obtain ⟨s,c,hs1,hs2⟩:=(by decide:∀ a b:F8,a≠0->b≠0->b≠a->∃ (s:F7)(c:F3),lF s c 1=a∧(lF s c 2=b∨lF s c 3=b)) (B 1) (B 2) (ne_of_gt (h0▸hB01)) (by rw [<-h0];exact B.injective.ne (by decide)) (B.injective.ne (by decide))
      exact ⟨⟨(s,c),⟨(lP s c)⁻¹*B,mem_filter.mpr ⟨mem_univ _,Or.inl ⟨hi s c B 0 0 (by rw [h0f,h0]),hi s c B 1 1 hs1,hs2.elim (fun h=>Or.inl (hi s c B 2 2 h)) (fun h=>Or.inr (hi s c B 2 3 h))⟩⟩⟩⟩,Subtype.ext (by simp [D,n01,hB01])⟩
    . obtain ⟨s,c,hsc⟩:=(by decide:∀ a b:F8,a≠0->b≠0->a<b->∃ (s:F7)(c:F3),(lF s c 1=a∧lF s c 2=b)∨(lF s c 1=b∧lF s c 2=a)) (B 0) (B 1) h0 (ne_of_gt (lt_trans (Fin.pos_of_ne_zero h0) hB01)) hB01
      rcases hsc with ⟨h1,h2⟩|⟨h1,h2⟩
      . exact ⟨⟨(s,c),⟨(lP s c)⁻¹*B,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨hi s c B 0 1 h1,hi s c B 1 2 h2⟩⟩⟩⟩,Subtype.ext (by simp [D,n01,hB01])⟩
      . exact ⟨⟨(s,c),⟨(lP s c)⁻¹*(B*swap (0:F8) 1),mem_filter.mpr ⟨mem_univ _,Or.inr ⟨hi s c _ 0 1 (by simpa using h1),hi s c _ 1 2 (by simpa using h2)⟩⟩⟩⟩,Subtype.ext (by simp [D,n01,mul_assoc,swap_mul_self,le_of_lt hB01])⟩
 rw [show (∑ A:P8,if A 0<A 1 then bz (pV 0 A)*(zV 0 A:Z2) else 0)=∑ B:{B//B∈S01},bz (pV 0 B.1)*(zV 0 B.1:Z2) by rw [<-sum_filter];exact (sum_coe_sort S01 _).symm,<-Equiv.sum_comp (ofBijective D hD),Fintype.sum_prod_type]
 have hDv:∀ (g:F7×F3)(A:{A//A∈R960}),bz (pV 0 (D (g,A)).1)*(zV 0 (D (g,A)).1:Z2)=bz (pV 0 A.1)*(zV 0 A.1:Z2):=fun g A=>by
  have hp:∀ B:P8,pV 0 (n01 B)=pV 0 B:=fun B=>by simp only [n01];split_ifs;rfl;exact pVs 0 B
  have hz:∀ B:P8,zV 0 (n01 B)=zV 0 B:=fun B=>by simp only [n01];split_ifs;rfl;exact zVs 0 B
  simp only [D,hp,hz];change bz (pV 0 (fun x=>lF g.1 g.2 (A.1 x)))*(zV 0 (fun x=>lF g.1 g.2 (A.1 x)):Z2)=_;rw [pVL,zVL]
 simp only [ofBijective_apply,hDv,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin]
 rw [nsmul_eq_mul,show ((7*3:ℕ):Z2)=1 by decide,one_mul,sum_coe_sort R960 (fun x=>bz (pV 0 x)*(zV 0 x:Z2))]
 let ch (t:F8×F8×F8):Finset P8:=univ.filter fun A=>A 0=t.1∧A 1=t.2.1∧A 2=t.2.2
 have hch:∀ a0 a1 a2:F8,a0≠a1->a0≠a2->a1≠a2->let l:=([0,1,2,3,4,5,6,7]:List F8).filter fun x=>x≠a0∧x≠a1∧x≠a2
   (∑ A∈ch (a0,a1,a2),bz (pV 0 A)*(zV 0 A:Z2))=bz (sX (pO l) (pF a0 a1 a2)):=by
  intro a0 a1 a2 h01 h02 h12 l;rw [sXs];have hl:l.Nodup:=List.Nodup.filter _ (by decide);rw [<-List.sum_toFinset _ (npO hl)]
  let toL (A:P8):List F8:=[A 3,A 4,A 5,A 6,A 7];apply sum_nbij toL
  . intro A hA;rw [List.mem_toFinset];have ⟨e0,e1,e2⟩:=(mem_filter.mp hA).2;exact mpO (pfn A a0 a1 a2 e0 e1 e2)
  . intro A1 h1 A2 h2 heq;have ⟨a10,a11,a12⟩:=(mem_filter.mp h1).2;have ⟨a20,a21,a22⟩:=(mem_filter.mp h2).2
    simp only [toL,List.cons.injEq,and_true] at heq
    exact Equiv.ext fun x=>by fin_cases x<;>first|exact a10.trans a20.symm|exact a11.trans a21.symm|exact a12.trans a22.symm|exact heq.1|exact heq.2.1|exact heq.2.2.1|exact heq.2.2.2.1|exact heq.2.2.2.2
  . intro p hp;rw [mem_coe,List.mem_toFinset] at hp;have hperm:=pmpO hp
    have hlen:p.length=5:=by rw [hperm.length_eq];exact (by decide:∀ a0 a1 a2:F8,a0≠a1->a0≠a2->a1≠a2->(([0,1,2,3,4,5,6,7]:List F8).filter fun x=>x≠a0∧x≠a1∧x≠a2).length=5) a0 a1 a2 h01 h02 h12
    rcases p with _|⟨x3,_|⟨x4,_|⟨x5,_|⟨x6,_|⟨x7,_|_⟩⟩⟩⟩⟩<;>simp at hlen
    have hbij:Function.Bijective (mF a0 a1 a2 x3 x4 x5 x6 x7):=Finite.injective_iff_bijective.mp fun i j hij=>by
     have hnd8:([a0,a1,a2,x3,x4,x5,x6,x7]:List F8).Nodup:=by
      have hnot:∀ y∈([x3,x4,x5,x6,x7]:List F8),y≠a0∧y≠a1∧y≠a2:=fun y hy=>by simpa using (List.mem_filter.mp (hperm.mem_iff.mp hy)).2
      refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun h=>(hnot a2 h).2.2 rfl,hperm.nodup_iff.mpr hl⟩⟩⟩
      . intro h;rcases List.mem_cons.mp h with rfl|h;exact h01 rfl;rcases List.mem_cons.mp h with rfl|h;exact h02 rfl;exact (hnot a0 h).1 rfl
      . intro h;rcases List.mem_cons.mp h with rfl|h;exact h12 rfl;exact (hnot a1 h).2.1 rfl
     have hget:∀ k:F8,([a0,a1,a2,x3,x4,x5,x6,x7]:List F8)[k.val]'(by simp)=mF a0 a1 a2 x3 x4 x5 x6 x7 k:=fun k=>by fin_cases k<;>rfl
     have h':(⟨i.val,by simp⟩:Fin ([a0,a1,a2,x3,x4,x5,x6,x7]:List F8).length)=⟨j.val,by simp⟩:=List.nodup_iff_injective_getElem.mp hnd8 (by dsimp only;rw [hget i,hget j];exact hij)
     exact Fin.ext (congrArg Fin.val h')
    exact ⟨ofBijective _ hbij,mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,rfl,rfl,rfl⟩),rfl⟩
  . intro A hA;have ⟨e0,e1,e2⟩:=(mem_filter.mp hA).2
    have hmk:(A:F8->F8)=mF a0 a1 a2 (A 3) (A 4) (A 5) (A 6) (A 7):=by funext x;fin_cases x<;>first|exact e0|exact e1|exact e2|rfl
    simp only [toL,pF,bza];rw [<-hmk];unfold zV;by_cases h1:zH iP 0 A=true;simp [h1,bz];by_cases h2:zH iN 0 A=true;simp [h1,h2,bz];simp [h1,h2,bz]
 let L:Finset (F8×F8×F8):={(0,1,2),(0,1,3),(1,2,0),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,2,7)}
 have hpart:R960=L.biUnion ch:=by
  ext A;simp only [R960,L,ch,mem_biUnion,mem_insert,mem_singleton,mem_filter,mem_univ,true_and];constructor
  . rintro (⟨h0,h1,h2|h2⟩|⟨h0,h1⟩)
    . exact ⟨(0,1,2),by simp,h0,h1,h2⟩
    . exact ⟨(0,1,3),by simp,h0,h1,h2⟩
    . have h20:A 2≠1:=fun h=>absurd (A.injective (h.trans h0.symm)) (by decide);have h21:A 2≠2:=fun h=>absurd (A.injective (h.trans h1.symm)) (by decide)
      refine ⟨(1,2,A 2),?_,h0,h1,rfl⟩;generalize h2:A 2=v;rw [h2] at h20 h21;fin_cases v<;>simp_all
  . rintro ⟨t,ht,h0,h1,h2⟩;rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp [h0,h1,h2]
 have hdisj:Set.PairwiseDisjoint (L:Set (F8×F8×F8)) ch:=fun t1 _ t2 _ hne=>disjoint_left.mpr fun A h1 h2=>
  have ⟨a1,b1,c1⟩:=(mem_filter.mp h1).2;have ⟨a2,b2,c2⟩:=(mem_filter.mp h2).2;hne (Prod.ext (a1.symm.trans a2) (Prod.ext (b1.symm.trans b2) (c1.symm.trans c2)))
 rw [hpart,sum_biUnion hdisj];dsimp only [L]
 rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,
  hch 0 1 2 (by decide) (by decide) (by decide),hch 0 1 3 (by decide) (by decide) (by decide),hch 1 2 0 (by decide) (by decide) (by decide),hch 1 2 3 (by decide) (by decide) (by decide),
  hch 1 2 4 (by decide) (by decide) (by decide),hch 1 2 5 (by decide) (by decide) (by decide),hch 1 2 6 (by decide) (by decide) (by decide),hch 1 2 7 (by decide) (by decide) (by decide)]
 change bz (sX (pO [3,4,5,6,7]) (pF 0 1 2))+(bz (sX (pO [2,4,5,6,7]) (pF 0 1 3))+(bz (sX (pO [3,4,5,6,7]) (pF 1 2 0))+(bz (sX (pO [0,4,5,6,7]) (pF 1 2 3))+
  (bz (sX (pO [0,3,5,6,7]) (pF 1 2 4))+(bz (sX (pO [0,3,4,6,7]) (pF 1 2 5))+(bz (sX (pO [0,3,4,5,7]) (pF 1 2 6))+bz (sX (pO [0,3,4,5,6]) (pF 1 2 7))))))))=1
 rw [tp.1,tp.2.1,tp.2.2.1,tp.2.2.2.1,tp.2.2.2.2.1,tp.2.2.2.2.2.1,tp.2.2.2.2.2.2.1,tp.2.2.2.2.2.2.2];decide
lemma kHT:HasTwoTorsion K17:=⟨z,zic,zb,⟨w,wic,wb⟩,fun ⟨u,hu,heq⟩=>by have h0:=pb u hu;rw [heq,pz] at h0;exact one_ne_zero h0⟩
end OMA.S_arxiv_1911_13297.Disproof
open OMA.S_arxiv_1911_13297 in
theorem OMA.disproof:¬ (type_of% @OMA.S_arxiv_1911_13297.main):=fun hmain =>
 ((hmain 8 Disproof.K17).mpr Disproof.kHT) Disproof.kPl
