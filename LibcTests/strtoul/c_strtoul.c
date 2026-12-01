#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); char hex[4096]; long b;
  while(fscanf(f,"%4095s %ld",hex,&b)==2 || 0){
    if(strcmp(hex,"-")==0) hex[0]=0;
    size_t n=strlen(hex)/2; char s[2100];
    for(size_t i=0;i<n;i++){unsigned v; sscanf(hex+2*i,"%2x",&v); s[i]=(char)v;} s[n]=0;
    char sentinel[8]; char*end=(char*)sentinel; errno=12345;
    unsigned long v=strtoul(s,&end,(int)b);
    int e=errno; long ofs = (end==(char*)sentinel)? -1 : (long)(end-s);
    printf("%lu\t%d\t%ld\n",v,e==12345?-1:e,ofs);
  }
}
