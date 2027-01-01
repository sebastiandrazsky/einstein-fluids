# The conditions M1 to M16

This file is the exact statement which the two programs prove.  It is the same list as in the paper.
M1 to M16 are strict inequalities between explicit functions on compact sets, except for $R_o\ge\frac34$ in M6, which is not strict, and for M13, which speaks of an ordinary differential equation.  $G=c=1$; the final mass is $1$ and the final rotation parameter is $a=1$ exactly.  Every double of a data file is taken as the exact binary fraction which it is.

## 1. The object

*Coordinates.* $(\tau,x,y,z)$, $\tau\in[0,1]$, $r_b\le\varrho\le1$, $\varrho^2=x^2+y^2+z^2$; $c=z^2/\varrho^2\in[0,1]$, $u=(\varrho-r_b)/(1-r_b)\in[0,1]$.  $L_k(x)=P_k(2x-1)$ (Legendre), $T_k(\tau)=\cos(k\arccos(2\tau-1))$ (Chebyshev).  The shell is $\overline\Omega=[0,1]\times\lbrace r_b\le\varrho\le1\rbrace$ with the boundaries $\Sigma_o$ ($\varrho=1$) and $\Sigma_i$ ($\varrho=r_b$).

*Embeddings of the boundaries.* For $s=o,i$ let $e^s_k(\tau,c)=\sum_{p,n}E^s[k][p][n]L_p(c)T_n(\tau)$, $k=0,\dots,3$; $\theta$ is the polar angle in the shell, $c=\cos^2\theta$:
$$r=R_s=\bar R_s(\tau)+4\tau(1-\tau)e^s_0,\quad v=V_s=e^s_1,\quad\cos\theta_K=C_s=\cos\theta\thinspace (1+(1-c)\mu_s),\ \mu_s=e^s_2,\quad\varphi_K=\varphi+e^s_3 ,$$
$\bar R_o=R0+(R1-R0)\tau$, $\bar R_i=r0+(r1-r0)\tau$, into the Kerr metric in ingoing coordinates with mass and rotation $(1,a)$ for $s=o$ and $(m,0)$ for $s=i$:
$$g=-(1-w)dv^2+2dv\thinspace dr-2aw\sin^2\theta_K\thinspace dv\thinspace d\varphi_K-2a\sin^2\theta_K\thinspace dr\thinspace d\varphi_K+\Sigma_Kd\theta_K^2+\sin^2\theta_K\thinspace (r^2+a^2+a^2w\sin^2\theta_K)\thinspace d\varphi_K^2,$$
$w=2M_sr/\Sigma_K$, $\Sigma_K=r^2+a^2\cos^2\theta_K$.

*Metric in the shell.* Let $h^s$ be the metric induced on $[0,1]\times S^2$ by the embedding $s$, and
$$b^s=\Big(h_{\tau\tau},\ \frac{h_{\tau\theta}}{\sin\cos},\ \frac{h_{\tau\varphi}}{\sin^2},\ \frac{h_{\varphi\varphi}}{\sin^2},\ \frac{h_{\theta\theta}-h_{\varphi\varphi}\cot^2}{\sin^2},\ \frac{h_{\theta\varphi}}{\sin^3\cos}\Big)$$
(smooth in $(\tau,c)$ after division).  Let $p_k=\mathrm{wt}_k(\tau)\sum P[k][b][n]L_i(u)L_j(c)T_n(\tau)$ with $\mathrm{wt}=(\text{Ascale}\thinspace \bar R_o,\bar R_o,\bar R_o,\bar R_o,\bar R_o^2,\dots,\bar R_o^2)$.  Of the ten functions $k=(k_A,k_{B-},k_{B+},k_C,k_D,k_{E'},k_F,k_G,k_{H-},k_{H+})$ those with the numbers $0,1,3,4,5,8$ are $u\thinspace b^o+(1-u)\thinspace b^i+4u(1-u)\thinspace p_k$, in the order of $b^s$; the others are $p_k$.  With $\mathsf v=1/\varrho^2$, $w_1=x\thinspace dx+y\thinspace dy$, $w_2=z\thinspace dz$, $w_3=x\thinspace dy-y\thinspace dx$
$$g=A\thinspace d\tau^2+2d\tau(B_1w_1+B_2w_2+Cw_3)+D(dx^2+dy^2)+E\thinspace dz^2+Fw_1^2+2Gw_1w_2+2Hw_1w_3+2Iw_2w_3,$$
$A=k_A$, $B_{1,2}=\frac{\mathsf v}2(k_{B+}\pm k_{B-})$, $C=\mathsf vk_C$, $D=\mathsf vk_D$, $F=\mathsf v(k_F-D)$, $G=\mathsf v(k_G-D)$, $E=\mathsf vk_{E'}-z^2(F-2G)$, $H,I=\frac{\mathsf v^2}2(k_{H+}\pm k_{H-})$.

*Currents.* $8\pi\sqrt{|g|}J=\nu\thinspace \partial_\tau+\omega\thinspace \partial_\varphi$ with $\nu=\sum\nu[b]L_i(u)L_j(c)$, $\omega=\sum\omega[b][n]L_i(u)L_j(c)T_n(\tau)$.  On $\Sigma_s$: $8\pi\thinspace \mathfrak j_s=\nu^s(c)\thinspace \partial_\tau+\omega^s(\tau,c)\thinspace \partial_\varphi$, a density with respect to $d\tau$ times the round measure of the unit sphere, $\nu^s=\sum\nu^s[p]L_p(c)$, $\omega^s=\sum\omega^s[p][n]L_p(c)T_n(\tau)$; $8\pi j_s=8\pi\mathfrak j_s\sin\theta/\sqrt{|h|}$.

*Notation for the boundary functions.*
$$Z_s=1+(1-c)\mu_s-2c\mu_s+2c(1-c)\partial_c\mu_s=\frac{\partial C_s}{\partial\cos\theta},\qquad Y_s=1-2c\mu_s-c(1-c)\mu_s^2=\frac{\sin^2\theta_K}{\sin^2\theta},$$
$$\mathcal D_sf=Z_s\thinspace \partial_\tau f-2c(1-c)\thinspace \partial_\tau\mu_s\thinspace \partial_cf\qquad(=Z_s\times\partial_\tau f\text{ at fixed }\theta_K),\qquad|\partial_{\theta_K}f|^2=\frac{4c(1-c)Y_s(\partial_cf)^2}{Z_s^2}.$$
$$w_o=V_o-R_o,\quad\hat w_o=V_o-R_o+\frac1{R_o},\qquad\hat w_i=V_i-R_i+\frac{m^2}{2(R_i-m)} .$$

## 2. The data files

`data/NAME.json` contains

- `degrees`: the integers `nr,nc,nt,nqo,nqi,nte,ntw,nqs,tri`;
- `parameters`: the doubles `a,m,R0,R1,r0,r1,b0,Ascale` as hexadecimal floating point numbers; $r_b$ is the double nearest to $\sqrt{b_0}$ (program 1 uses this number, program 2 an interval that contains it and $\sqrt{b_0}$);
- `X`: the coefficients as hexadecimal doubles, in the order $P[10][n_b][nt]$, $E^o[4][nqo][nte]$, $E^i[4][nqi][nte]$, $\nu[n_b]$, $\omega[n_b][ntw]$, $\nu^o[nqs]$, $\omega^o[nqs][ntw]$, $\nu^i[nqs]$, $\omega^i[nqs][ntw]$, where $b=1..n_b$ numbers the pairs $(i,j)$, $j=0..nc$ (outer loop), $i=0..nr$, with $i(nc+1)+j\thinspace nr\le nr(nc+1)$ if `tri` is 1;
- `mass_ratio`: $m$ as a fraction; `constants`: the six numbers of Section 3; `settings`: the numbers of cells and steps which the programs use.  The settings change the work and not the statement.

## 3. The constants

Every file has six constants $\tau_b$ (dyadic) and $v_\ast,r_a,r_c,v_c,v_1$ (given as exact multiples of $m$).  They were chosen by hand or by a search in floating point; M11 to M16 say what they must satisfy.  With $F(s)=\frac{s^3}3-\frac{s^2}2+s-\ln(1+s)$ let
$$v_\star(r)=v_\ast-4m\Big[F\big(\sqrt{r/2m}\big)-F(1)\Big],\qquad v_a=v_\star(r_a),\qquad U(v,r)=v-2r-4m\ln\Big(\frac r{2m}-1\Big)\quad(r\gt 2m).$$
$v=v_\star(r)$ is the path of the surface of the star: a radial geodesic of energy $1$ that crosses $r=2m$ at $v=v_\ast$.

| file | $m$ | $\tau_b$ | $v_\ast/m$ | $r_a/m$ | $r_c/m$ | $v_c/m$ | $v_1/m$ |
|---|---|---|---|---|---|---|---|
| m030a | 0.3 | 5/32 | -38/5 | 9/4 | 9/4 | 1/2 | -3/2 |
| m030b | 0.3 | 3/16 | -239/20 | 13/5 | 9/4 | 7/5 | -3/5 |
| m010 | 0.1 | 7/32 | -537/10 | 4 | 12/5 | -41/10 | -61/10 |
| m490 | 0.4902... | 1/64 | -127/74 | 309/151 | 362/179 | -317/293 | -298/213 |
| m501 | 0.5009... | 3/256 | -88803/100000 | 1017/500 | 202691/100000 | -59203/100000 | -74003/100000 |
| m547 | 0.5474... | 1/128 | -56/33 | 620/303 | 527/260 | -332/217 | -455/282 |
| m583 | 0.5827... | 1/128 | -183/154 | 145/71 | 581/288 | -224/229 | -13/12 |

"0.3" and "0.1" stand for the doubles nearest to these numbers.

## 4. The conditions

$\hat T=G^{ab}[g]$, $\hat J=8\pi J$, $\hat n=-g_{ab}\hat T^{ab}$.  The pair $(\hat T,\hat J)$ is in $\mathcal D$ iff $\hat n\gt 0$, $\hat T-\hat J\otimes\hat J/\hat n$ is positive definite and $-g(\hat J,\hat J)\gt \hat n^2$; equivalently, the $5\times5$ matrix with the blocks $\hat T,\hat J,\hat J^t,\hat n$ is positive definite and $-g(\hat J,\hat J)\gt \hat n^2$.  On $\Sigma_s$ the same for $3\times3$ tensors.

**Local conditions**

- **M1 (shell).** $(\hat T,\hat J)\in\mathcal D$ on $\overline\Omega$.
- **M2 (outer layer).** Let $n$ be the unit normal of $\Sigma_o$ that points out of the shell into the Kerr exterior, $K^-$ computed with $g$ in the shell, $K^+$ with Kerr, $K=\frac12\mathcal L_nh$, $L=K^+-K^-$, $\hat S_{ab}=-(L_{ab}-h_{ab}\mathrm{tr}L)$.  Then $(\hat S,8\pi j_o)\in\mathcal D$ on $\Sigma_o$, and $\hat S^{ab}K^+_{ab}\lt 0$.
- **M3 (inner layer).** The same on $\Sigma_i$ with $n$ the unit normal that points out of the shell into the Schwarzschild region (towards smaller $r$) and $K^+$ computed with Schwarzschild of mass $m$.
- **M4 (direction of the currents).** $\nu\gt 0$ at one point of the shell, and $\nu^o\gt 0$, $\nu^i\gt 0$ at one point each.
- **M5 (signature, time function).** On $\overline\Omega$: $g(\partial_\tau,\partial_\tau)\lt 0$, $g$ has the signature $(-+++)$, and $g^{\tau\tau}\lt 0$.

**Boundary functions,** $(\tau,c)\in[0,1]^2$

- **M6.** $Z_o\gt 0$, $Z_i\gt 0$, $R_i\gt m$, $R_o\ge\frac34$, $R1\lt 1$, $r1\lt 2m$.
- **M7.** $\mathcal D_oV_o\gt 0$, $\mathcal D_ow_o\gt 0$, $\mathcal D_o\hat w_o\gt 0$ on $\Sigma_o$; $\mathcal D_iV_i\gt 0$, $\mathcal D_i\hat w_i\gt 0$ on $\Sigma_i$.
- **M8.** $4c(1-c)\thinspace Y_o\thinspace (\partial_c\hat w_o)^2\lt \big(8-(1-c)Y_o\big)Z_o^2$.
- **M9.** $4c(1-c)\thinspace Y_i\thinspace (\partial_c\hat w_i)^2\lt m^2Z_i^2$, and $\max_c\hat w_i(\tau,c)-\min_c\hat w_i(\tau,c)\lt m$ for every $\tau$.
- **M10.** $\mathcal D_oR_o\lt 0$ at all points of $\Sigma_o$ with $R_o\ge1$; $\mathcal D_iR_i\lt 0$ on $\Sigma_i$.

**Conditions with the constants of Section 3**

- **M11 (the star stays inside).** $V_i(\tau,c)\gt v_\star(R_i(\tau,c))$ on $[0,1]^2$.
- **M12 (spheres of the slices at $\tau=0$ and $\tau=\tau_b$).** For $\tau=0$ and for $\tau=\tau_b$ the following spheres have positive outgoing null expansion, and the hypersurfaces which they sweep out are spacelike.
  - (s) *Shell:* $\varrho=$ const in $\tau=$ const, $r_b\le\varrho\le1$.
  - (o) *Kerr region:* $r=R_o/e$, $v=w_o+R_o/e$, $0\lt e\le1$.  After scaling by $e$ this is the sphere $r=R_o$, $v=e\thinspace w_o+R_o$ in Kerr with mass $e$ and rotation $e\thinspace a$; the condition is asked for $e\in[0,1]$, $e=0$ included.
  - (i) *Gap:* $r=(1-e)R_i+e\thinspace \bar r$, $v=(1-e)V_i+e\thinspace \bar v$, $0\le e\le1$, in Schwarzschild of mass $m$, with $(\bar r,\bar v)=(r_a,v_a)$ for $\tau=0$ and $(r_c,v_c)$ for $\tau=\tau_b$.  All radii are $\gt 2m$.
- **M13 (signals).** For every polar angle $\theta$ let $s(\tau,\varrho,\theta)$ be the largest $d\varrho/d\tau$ of causal vectors in $\mathrm{span}(\partial_\tau,\partial_\varrho,\partial_\varphi)$.  The solution of $d\varrho/d\tau=s$ that starts at $\varrho=r_b$ at $\tau=\tau_b$ reaches $\varrho=1$ at a time $\tau_e(\theta)\le\tau_E\lt 1$, where $\tau_E$ is a number with $R_o(\tau,c)\gt 1$ for all $\tau\le\tau_E$ and all $c$.
- **M14 (star on the first slice).** $2m\lt r_a\lt r0$; $v_a\lt V_i(0,c)$; $U(V_i(0,c),r0)\lt U(v_a,r_a)\lt U(V_i(\tau_b,c),R_i(\tau_b,c))$; $R_i(\tau_b,c)\gt 2m$, for all $c$.
- **M15 (first horizon).** $v_\ast\lt v_1\lt v_c$, $r_c\gt 2m$, $v_c\lt V_i(\tau_b,c)$, $r_c\lt R_i(\tau_b,c)$, $U(v_c,r_c)\gt U(V_i(\tau_b,c),R_i(\tau_b,c))$, and $v_c-v_1\lt 2r_c$.
- **M16 (length).** $R_i(\tau,c)\gt 2m$ for $0\le\tau\le\tau_b$.

M1 to M5 are the expensive ones.  All conditions except M1, M5, M12(s) and M13 contain only the boundary polynomials and are functions of at most three variables.
